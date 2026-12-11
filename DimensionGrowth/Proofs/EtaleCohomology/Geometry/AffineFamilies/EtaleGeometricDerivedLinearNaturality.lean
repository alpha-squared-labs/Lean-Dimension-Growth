/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricDerivedLinear

/-! The coefficient action on geometric compact cohomology and on its integral inverse limit. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Frobenius Stacks.Cohomology.GlobalSections
namespace DimensionGrowth.EtaleSiteComparison
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable (R : Type) [CommRing R] {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f)) (n : ℕ)
local notation "πk" => fieldBaseChangeProj (Over.mk j.toBase) Ω
local notation "Jk" => (fieldBaseChange (Over.mk j.toBase) Ω).smallEtaleTopology
local notation "T" => arithmeticPullback (πk) AddCommGrpCat.{0} ⋙ Sheaf.functorH.{0,0} (Jk) n
local notation "V" => sheafCompose j.space.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})
local notation "L" => ModuleCat.uliftFunctor.{1,0} R
local notation "J" => sheafCompose X.smallEtaleTopology (L)
local notation "E" => extensionByZero j.immersion R
local notation "H" => (E) ⋙ realizedLinearFunctor R (T)
local notation "D" => Stacks.DerivedIndexing.singlePlusFunctor (EtaleModules.{0,0} R X) 0 ⋙
  compactSupportFrobeniusFunctor.{0,0} R f j Ω ⋙ DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} R) (n : ℤ)

private def linearComponent (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) :
    (L).obj ((H).obj F) ≅ (D).obj ((J).obj F) :=
  ((ULift.moduleEquiv (R := R) (M := ((H).obj F))).trans
    (geometricCompactDerivedLinearEquiv R Ω f j n F)).toModuleIso

private theorem linearComponent_apply (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (x : ↑((H).obj F)) :
    (linearComponent R Ω f j n F).hom (ULift.up x) =
      (geometricCompactDerivedIso R Ω f j n).hom.app F (ULift.up x) :=
  (geometricCompactDerivedLinearEquiv_apply R Ω f j n F x).trans
    (geometricCompactDerivedIso_apply R Ω f j n F x).symm

set_option maxHeartbeats 750000 in
private theorem linearComponent_naturality {F G : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)} (a : F ⟶ G) :
    (L).map ((H).map a) ≫ (linearComponent R Ω f j n G).hom =
      (linearComponent R Ω f j n F).hom ≫ (D).map ((J).map a) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x⟩
  exact (linearComponent_apply R Ω f j n G (((H).map a) x)).trans
    ((ConcreteCategory.congr_hom ((geometricCompactDerivedIso R Ω f j n).hom.naturality a)
      (ULift.up x)).trans (congrArg (fun z => ((D).map ((J).map a)) z)
        (linearComponent_apply R Ω f j n F x).symm))

/-- The degreewise linear comparison is natural on the category of arithmetic sheaves. -/
def geometricCompactDerivedLinearIso : (H) ⋙ (L) ≅ (J) ⋙ (D) :=
  NatIso.ofComponents (F := (H) ⋙ (L)) (G := (J) ⋙ (D)) (linearComponent R Ω f j n)
    (fun a => linearComponent_naturality R Ω f j n a)

private theorem linearIso_apply (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (x : ↑((H).obj F)) :
    (geometricCompactDerivedLinearIso R Ω f j n).hom.app F (ULift.up x) =
      (geometricCompactDerivedIso R Ω f j n).hom.app F (ULift.up x) :=
  linearComponent_apply R Ω f j n F x

private theorem liftedModuleSquare {A : Type*} [Category* A]
    (P : A ⥤ ModuleCat.{0} R) (Q : A ⥤ ModuleCat.{1} R)
    (e : P ⋙ (L) ≅ Q) (d : P ⟶ P) (b : Q ⟶ Q)
    (h : ∀ F (x : ↑(P.obj F)), e.hom.app F (ULift.up ((d.app F).hom x)) =
      (b.app F).hom (e.hom.app F (ULift.up x))) :
    Functor.whiskerRight d (L) ≫ e.hom = e.hom ≫ b := by
  apply NatTrans.ext
  funext F
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun ⟨x⟩ => h F x

private theorem linearIso_value (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (x : ↑((H).obj F)) :
    ((geometricCompactDerivedLinearIso R Ω f j n).hom.app F).hom (ULift.up x) =
      geometricCompactDerivedEquiv (Ω := Ω) R f j F n x :=
  (linearIso_apply R Ω f j n F x).trans (geometricCompactDerivedIso_apply R Ω f j n F x)

variable [Fintype k] (p q : ℕ) [Fact p.Prime] [CharP k p] [CharP Ω p]
  (hcard : Fintype.card k = p ^ q) (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ x, σ x = x ^ Fintype.card k)
local notation "sk" => IsPullback.of_hasPullback j.toBase (specAlgebraMap k Ω)
local notation "δ" => deckCohomology (πk) (baseChangedConstantIso (sk) σ.symm)
  (baseChangedConstantIso_projection (sk) σ.symm) n
local notation "d" => Functor.whiskerLeft (E) (realizedLinearAction R (T) (δ))
local notation "φ" => Functor.whiskerLeft (Stacks.DerivedIndexing.singlePlusFunctor (EtaleModules.{0,0} R X) 0)
  (Functor.whiskerRight (canonicalCompactSupportFrobeniusNatTrans.{0,0} R f j Ω p q hcard)
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} R) (n : ℤ)))

include hσ in
private theorem linearIso_frobenius_value (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (x : ↑((H).obj F)) :
    ((geometricCompactDerivedLinearIso R Ω f j n).hom.app F).hom (ULift.up (((d).app F).hom x)) =
      ((φ).app ((J).obj F)).hom (((geometricCompactDerivedLinearIso R Ω f j n).hom.app F).hom (ULift.up x)) :=
  (linearIso_value R Ω f j n F (((d).app F).hom x)).trans
    ((geometricCompactDerivedEquiv_frobenius R f j p q hcard σ hσ F n x).trans
      (congrArg (fun z => ((φ).app ((J).obj F)).hom z) (linearIso_value R Ω f j n F x).symm))

include hσ in
/-- The original linear deck action and the canonical derived Frobenius agree
under the natural comparison of coefficient functors. -/
theorem geometricCompactDerivedLinearIso_frobenius :
    Functor.whiskerRight (d) (L) ≫ (geometricCompactDerivedLinearIso R Ω f j n).hom =
      (geometricCompactDerivedLinearIso R Ω f j n).hom ≫ Functor.whiskerLeft (J) (φ) :=
  liftedModuleSquare R (H) ((J) ⋙ (D)) (geometricCompactDerivedLinearIso R Ω f j n)
    (d) (Functor.whiskerLeft (J) (φ)) (linearIso_frobenius_value R Ω f j n p q hcard σ hσ)

end DimensionGrowth.EtaleSiteComparison
