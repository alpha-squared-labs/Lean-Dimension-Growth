/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricDerivedNaturality
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilModTwoIncidenceFrobenius
import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactDualEvaluation
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportSheafCohomologyLinear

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

private theorem compactCoefficientLift_smul (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (a : R) :
    (J).map (a • 𝟙 F) = a • 𝟙 ((J).obj F) := by
  apply Sheaf.hom_ext
  ext W x
  rfl

theorem geometricCompactDerivedEquiv_smul (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
    (a : R) (x : ↑((H).obj F)) :
    geometricCompactDerivedEquiv (Ω := Ω) R f j F n (a • x : (H).obj F) =
      @HSMul.hSMul R ↑((D).obj ((J).obj F)) ↑((D).obj ((J).obj F)) _ a
        (geometricCompactDerivedEquiv (Ω := Ω) R f j F n x) := by
  let e : ↑((H).obj F) ≃+ ↑((D).obj ((J).obj F)) := geometricCompactDerivedEquiv (Ω := Ω) R f j F n
  let _ : Functor.Linear R (D) := compactSupportSheafCohomology_linear R f j Ω (n : ℤ)
  let P := (E) ⋙ (V) ⋙ (T)
  have hsource : (P.map (a • 𝟙 F)) x = (a • x : (H).obj F) := by
    change (T).map ((V).map ((E).map (a • 𝟙 F))) x = _
    rw [extensionByZero_smul_identity, coefficientEnd_forget]
    rfl
  have h := ConcreteCategory.congr_hom ((geometricCompactDerivedIso R Ω f j n).hom.naturality
    (a • 𝟙 F)) (ULift.up x)
  have htarget : (D).map ((J).map (a • 𝟙 F)) = a • 𝟙 ((D).obj ((J).obj F)) := by
    rw [compactCoefficientLift_smul, Functor.map_smul, (D).map_id]
  calc
    e (a • x : (H).obj F) = (geometricCompactDerivedIso R Ω f j n).hom.app F
        (ULift.up (P.map (a • 𝟙 F) x)) := by
          rw [hsource]; exact (geometricCompactDerivedIso_apply R Ω f j n F _).symm
    _ = ((D).map ((J).map (a • 𝟙 F))) ((geometricCompactDerivedIso R Ω f j n).hom.app F
        (ULift.up x)) := h
    _ = a • (e x : (D).obj ((J).obj F)) := by rw [htarget, geometricCompactDerivedIso_apply]; rfl

/-- The comparison respects the scalar action induced by the original arithmetic sheaf. -/
@[expose] def geometricCompactDerivedLinearEquiv (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) :
    (H).obj F ≃ₗ[R] (D).obj ((J).obj F) where
  __ := geometricCompactDerivedEquiv (Ω := Ω) R f j F n
  map_smul' := geometricCompactDerivedEquiv_smul R Ω f j n F

theorem geometricCompactDerivedLinearEquiv_apply (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
    (x : ↑((H).obj F)) : geometricCompactDerivedLinearEquiv R Ω f j n F x =
      geometricCompactDerivedEquiv (Ω := Ω) R f j F n x := rfl

end DimensionGrowth.EtaleSiteComparison
