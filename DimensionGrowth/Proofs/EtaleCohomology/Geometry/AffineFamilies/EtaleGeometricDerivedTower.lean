/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricDerivedNaturality

/-! Naturality of geometric compact cohomology on the arithmetic coefficient tower. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Frobenius Stacks.Cohomology.GlobalSections
namespace DimensionGrowth.EtaleSiteComparison
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

section Comparison
variable {I A B C D E : Type*} [Category* I] [Category* A] [Category* B]
  [Category* C] [Category* D] [Category* E]
  [HasLimitsOfShape I C] [HasLimitsOfShape I D] [HasLimitsOfShape I E]
  (H : A ⥤ C) (P : A ⥤ B) (K : B ⥤ D) (L : C ⥤ E) (U : D ⥤ E)
  [PreservesLimitsOfShape I L] [PreservesLimitsOfShape I U]
  (c : H ⋙ L ≅ P ⋙ K ⋙ U) (S : I ⥤ A) (T : I ⥤ B) (e : S ⋙ P ≅ T)

private def compareCoefficientLimits : L.obj (limit (S ⋙ H)) ≅ U.obj (limit (T ⋙ K)) :=
  preservesLimitIso L (S ⋙ H) ≪≫ lim.mapIso
    (Functor.isoWhiskerLeft S c ≪≫ Functor.isoWhiskerRight e (K ⋙ U)) ≪≫
    (preservesLimitIso U (T ⋙ K)).symm

end Comparison

section Diagram
variable {I A B C D E : Type*} [Category* I] [Category* A] [Category* B]
  [Category* C] [Category* D] [Category* E]
  {H : A ⥤ C} {P : A ⥤ B} {K : B ⥤ D} {L : C ⥤ E} {U : D ⥤ E}
  (c : H ⋙ L ≅ P ⋙ K ⋙ U) (S : I ⥤ A) (T : I ⥤ B) (e : S ⋙ P ≅ T)
  (d : H ⟶ H) (f : K ⟶ K)
private theorem coefficientDiagram_square (h : Functor.whiskerRight d L ≫ c.hom =
    c.hom ≫ Functor.whiskerLeft P (Functor.whiskerRight f U)) :
    Functor.whiskerRight (Functor.whiskerLeft S d) L ≫
      (Functor.isoWhiskerLeft S c ≪≫ Functor.isoWhiskerRight e (K ⋙ U)).hom =
    (Functor.isoWhiskerLeft S c ≪≫ Functor.isoWhiskerRight e (K ⋙ U)).hom ≫
      Functor.whiskerRight (Functor.whiskerLeft T f) U := by
  apply NatTrans.ext
  funext i
  have w : L.map (d.app (S.obj i)) ≫ c.hom.app (S.obj i) =
      c.hom.app (S.obj i) ≫ U.map (f.app (P.obj (S.obj i))) := NatTrans.congr_app h (S.obj i)
  have v : U.map (f.app (P.obj (S.obj i))) ≫ (K ⋙ U).map (e.hom.app i) =
      (K ⋙ U).map (e.hom.app i) ≫ U.map (f.app (T.obj i)) :=
    ((Functor.whiskerRight f U).naturality (e.hom.app i)).symm
  change L.map (d.app (S.obj i)) ≫ (c.hom.app (S.obj i) ≫ (K ⋙ U).map (e.hom.app i)) =
    (c.hom.app (S.obj i) ≫ (K ⋙ U).map (e.hom.app i)) ≫ U.map (f.app (T.obj i))
  rw [← Category.assoc,w,Category.assoc,v,Category.assoc]

end Diagram

section Naturality
variable {I A B C : Type*} [Category* I] [Category* A] [Category* B] [Category* C]
  [HasLimitsOfShape I A] [HasLimitsOfShape I B] [HasLimitsOfShape I C]
  {S : I ⥤ A} {T : I ⥤ B} (L : A ⥤ C) (U : B ⥤ C)
  [PreservesLimitsOfShape I L] [PreservesLimitsOfShape I U]
  (e : S ⋙ L ≅ T ⋙ U) (a : S ⟶ S) (b : T ⟶ T)

private theorem limitComparison_intertwines (h : Functor.whiskerRight a L ≫ e.hom = e.hom ≫ Functor.whiskerRight b U) :
    L.map (lim.map a) ≫ (preservesLimitIso L S ≪≫ lim.mapIso e ≪≫ (preservesLimitIso U T).symm).hom =
      (preservesLimitIso L S ≪≫ lim.mapIso e ≪≫ (preservesLimitIso U T).symm).hom ≫ U.map (lim.map b) := by
  have hL : L.map (lim.map a) ≫ (preservesLimitIso L S).hom =
      (preservesLimitIso L S).hom ≫ lim.map (Functor.whiskerRight a L) :=
    (preservesLimitNatIso L).hom.naturality a
  have hU : lim.map (Functor.whiskerRight b U) ≫ (preservesLimitIso U T).inv =
      (preservesLimitIso U T).inv ≫ U.map (lim.map b) :=
    (preservesLimitNatIso U).inv.naturality b
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% hL, ← lim.map_comp_assoc, h, lim.map_comp_assoc, hU]

end Naturality

section Equivariance

variable {I A B C D E : Type*} [Category* I] [Category* A] [Category* B]
  [Category* C] [Category* D] [Category* E]
  [HasLimitsOfShape I C] [HasLimitsOfShape I D] [HasLimitsOfShape I E]
  (H : A ⥤ C) (P : A ⥤ B) (K : B ⥤ D) (L : C ⥤ E) (U : D ⥤ E)
  [PreservesLimitsOfShape I L] [PreservesLimitsOfShape I U]
  (c : H ⋙ L ≅ P ⋙ K ⋙ U) (S : I ⥤ A) (T : I ⥤ B) (e : S ⋙ P ≅ T)
  (d : H ⟶ H) (f : K ⟶ K)

set_option maxHeartbeats 800000 in
private theorem compareCoefficientLimits_intertwines (h : Functor.whiskerRight d L ≫ c.hom =
    c.hom ≫ Functor.whiskerLeft P (Functor.whiskerRight f U)) :
    L.map (lim.map (Functor.whiskerLeft S d)) ≫ (compareCoefficientLimits H P K L U c S T e).hom =
      (compareCoefficientLimits H P K L U c S T e).hom ≫ U.map (lim.map (Functor.whiskerLeft T f)) := by
  unfold compareCoefficientLimits
  exact limitComparison_intertwines (S := S ⋙ H) (T := T ⋙ K) L U (Functor.isoWhiskerLeft S c ≪≫ Functor.isoWhiskerRight e (K ⋙ U))
    (Functor.whiskerLeft S d) (Functor.whiskerLeft T f) (coefficientDiagram_square (H := H) (P := P) (K := K) (L := L) (U := U) c S T e d f h)

end Equivariance

variable (R : Type) [CommRing R] {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (j : CompactificationOf (Over.mk f)) (n : ℕ)
local notation "πk" => fieldBaseChangeProj (Over.mk j.toBase) Ω
local notation "Jk" => (fieldBaseChange (Over.mk j.toBase) Ω).smallEtaleTopology
local notation "L" => AddCommGrpCat.uliftFunctor.{1,0}
local notation "M" => ModuleCat.{1} R
local notation "U" => forget₂ (M) AddCommGrpCat.{1}
local notation "liftM" => sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} R)
local notation "H" => extensionByZero j.immersion R ⋙ sheafCompose j.space.smallEtaleTopology
  (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}) ⋙ arithmeticPullback (πk) AddCommGrpCat.{0} ⋙
    Sheaf.functorH.{0,0} (Jk) n
local notation "D" => Stacks.DerivedIndexing.singlePlusFunctor (EtaleModules.{0,0} R X) 0 ⋙
  compactSupportFrobeniusFunctor.{0,0} R f j Ω ⋙ DerivedCategory.Plus.homologyFunctor (M) (n : ℤ)

variable {I : Type} [Category.{0} I] (S : I ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
  (T : I ⥤ EtaleModules.{0,0} R X) (e : S ⋙ sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} R) ≅ T)

/-- An isomorphism of coefficient diagrams identifies the original geometric compact
inverse limit with the underlying additive group of the limit of Stacks derived modules. -/
def geometricCompactDerivedLimit :
    (L).obj (limit (S ⋙ (H))) ≅ (U).obj (limit (T ⋙ (D))) :=
  compareCoefficientLimits (H) (liftM) (D) (L) (U) (geometricCompactDerivedIso R Ω f j n) S T e

variable [Fintype k] (p l : ℕ) [Fact p.Prime] [CharP k p] [CharP Ω p]
  (hcard : Fintype.card k = p ^ l) (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ x, σ x = x ^ Fintype.card k)
local notation "sk" => IsPullback.of_hasPullback j.toBase (specAlgebraMap k Ω)
local notation "C" => extensionByZero j.immersion R ⋙ sheafCompose j.space.smallEtaleTopology
  (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})
local notation "δ" => Functor.whiskerLeft (C) (deckCohomology (πk) (baseChangedConstantIso (sk) σ.symm)
  (baseChangedConstantIso_projection (sk) σ.symm) n)
local notation "φ" => Functor.whiskerLeft (Stacks.DerivedIndexing.singlePlusFunctor (EtaleModules.{0,0} R X) 0)
  (Functor.whiskerRight (canonicalCompactSupportFrobeniusNatTrans.{0,0} R f j Ω p l hcard)
    (DerivedCategory.Plus.homologyFunctor (M) (n : ℤ)))

include hσ in
/-- On the integral inverse limit the small deck action corresponds to the
limit of the canonical derived Frobenius endomorphisms on the chosen coefficient tower. -/
theorem geometricCompactDerivedLimit_frobenius :
    (L).map (lim.map (Functor.whiskerLeft S (δ))) ≫ (geometricCompactDerivedLimit R Ω f j n S T e).hom =
      (geometricCompactDerivedLimit R Ω f j n S T e).hom ≫
        (U).map (lim.map (Functor.whiskerLeft T (φ))) :=
  compareCoefficientLimits_intertwines (H) (liftM) (D) (L) (U)
    (geometricCompactDerivedIso R Ω f j n) S T e (δ) (φ)
    (geometricCompactDerivedIso_frobenius R Ω f j n p l hcard σ hσ)

end DimensionGrowth.EtaleSiteComparison
