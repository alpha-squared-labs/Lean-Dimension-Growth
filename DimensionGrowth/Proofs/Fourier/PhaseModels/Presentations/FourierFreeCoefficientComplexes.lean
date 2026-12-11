/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierFreeCoefficientSplitting
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFlatRestrictionReflection

/-! Finite free coefficient splittings for the actual bounded constructible
complexes. A cochain representative transports the finite sum of retractions
through the localization and the fully faithful bounded subcategories. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {R S : Type} [CommRing R] [CommRing S] [Finite R] [Finite S] [Algebra R S]
    {d : ℕ} (b : Module.Basis (Fin d) R S) (flat : (algebraMap R S).Flat) (k : Type) [Field k] (m : ℕ)
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "A" => EtaleModules.{0,0} R (V)
local notation "P" T:arg => vectorBoundedConstructible k m T
local notation "L" => boundedConstructibleFlatExtend (algebraMap R S) flat k m
local notation "U" => boundedConstructibleFiniteRingRestrict (algebraMap R S) k m

include b in
/-- On a bounded constructible complex, the composition of free extension
and restriction has a finite family of retractions to the original complex
whose opposite composites sum to the identity. -/
theorem boundedConstructible_freeCoefficientSplitting (X : (P R).FullSubcategory) :
    ∃ (u : Fin d → (X ⟶ (U).obj ((L).obj X))) (v : Fin d → ((U).obj ((L).obj X) ⟶ X)),
      (∀ i, u i ≫ v i = 𝟙 _) ∧ ∑ i, v i ≫ u i = 𝟙 _ := by
  let J := (P R).ι ⋙ DerivedCategory.Plus.ι
  let Q := DerivedCategory.Q (C := (A))
  let K := Q.objPreimage (J.obj X)
  let e := Q.objObjPreimageIso (J.obj X)
  let T := etaleModuleExtendScalars (algebraMap R S) (V)
  let G := etaleModuleRestrictScalars (algebraMap R S) (V)
  let adj := etaleModuleExtendScalarsAdj (algebraMap R S) (V)
  have : T.IsLeftAdjoint := adj.isLeftAdjoint
  have : T.Additive := adj.left_adjoint_additive
  have : PreservesFiniteLimits T := flatEtaleExtendScalars_preservesFiniteLimits _ flat _
  let H := T ⋙ G
  obtain ⟨a,c,retract,total⟩ := exists_freeCoefficientSplitting b (V)
  let σ := ComplexShape.up ℤ
  let α (i : Fin d) := ((a i).mapHomologicalComplex σ).app K
  let β (i : Fin d) := ((c i).mapHomologicalComplex σ).app K
  have ret (i : Fin d) : α i ≫ β i = 𝟙 _ := by
    ext j : 1
    exact congr_app (retract i) (K.X j)
  have eq : ∑ i : Fin d, β i ≫ α i = 𝟙 _ := by
    ext j : 1
    let D := HomologicalComplex.eval (A) σ j
    change D.map (∑ i, β i ≫ α i) = _
    rw [D.map_sum]
    simp only [D.map_comp]
    change ∑ i, (c i).app (K.X j) ≫ (a i).app (K.X j) = 𝟙 _
    simpa only [NatTrans.app_sum,NatTrans.comp_app,NatTrans.id_app] using congr_app total (K.X j)
  let e₀ := Q.mapIso ((Functor.mapHomologicalComplexIdIso (A) σ).app K) ≪≫ e
  let e₁ : Q.obj ((H.mapHomologicalComplex σ).obj K) ≅ J.obj ((U).obj ((L).obj X)) :=
    (H.mapDerivedCategoryFactors.app K).symm ≪≫ H.mapDerivedCategory.mapIso e ≪≫
      (Functor.mapDerivedCategoryCompIso T G).symm.app _
  let u (i : Fin d) := e₀.inv ≫ Q.map (α i) ≫ e₁.hom
  let v (i : Fin d) := e₁.inv ≫ Q.map (β i) ≫ e₀.hom
  refine ⟨fun i ↦ J.preimage (u i),fun i ↦ J.preimage (v i),fun i ↦ J.map_injective ?_,J.map_injective ?_⟩
  · simp only [J.map_comp,J.map_preimage,J.map_id,u,v,Category.assoc,Iso.hom_inv_id_assoc,← Q.map_comp_assoc,
      ret,Q.map_id,Category.id_comp,Iso.inv_hom_id]
  · simp only [J.map_sum,J.map_comp,J.map_preimage,J.map_id,u,v,Category.assoc,Iso.hom_inv_id_assoc,← Q.map_comp_assoc]
    rw [← Preadditive.comp_sum,← Preadditive.sum_comp,← Q.map_sum,eq,Q.map_id,Category.id_comp,Iso.inv_hom_id]

include b in
/-- Every prescribed scalar annihilator of the identity can be tested
after positive-rank free extension, including in a torsion category. -/
theorem freeExtend_annihilator_iff (i : Fin d) (X : (P R).FullSubcategory) (a : ℕ) :
    a • 𝟙 ((L).obj X) = 0 ↔ a • 𝟙 X = 0 := by
  let adj := boundedConstructibleFlatAdjunction (algebraMap R S) flat k m
  have : (U).Additive := by unfold boundedConstructibleFiniteRingRestrict; infer_instance
  have : (L).Additive := adj.left_adjoint_additive
  constructor
  · intro h
    obtain ⟨u,v,ret,_⟩ := boundedConstructible_freeCoefficientSplitting b flat k m X
    have hz : a • 𝟙 ((U).obj ((L).obj X)) = 0 := by
      rw [← (U).map_id,← (U).map_nsmul,h,(U).map_zero]
    simpa only [Preadditive.comp_nsmul,Preadditive.nsmul_comp,Category.id_comp,
      ret,comp_zero,zero_comp] using congrArg (fun f ↦ u i ≫ f ≫ v i) hz
  · intro h
    rw [← (L).map_id,← (L).map_nsmul,h,(L).map_zero]

include b in
/-- A positive-rank free extension detects each upper support bound on
the original complex. -/
theorem vectorUpperCondition_freeExtend_iff (i : Fin d) (X : (P R).FullSubcategory) (t : ℤ) :
    vectorUpperCondition k m S t ((L).obj X) ↔ vectorUpperCondition k m R t X := by
  refine ⟨fun upper ↦ ?_,vectorUpperCondition_flatExtend _ flat k m X t⟩
  have res := (vectorUpperCondition_finiteRingRestrict_iff (algebraMap R S) k m _ t).mpr upper
  obtain ⟨u,v,ret,_⟩ := boundedConstructible_freeCoefficientSplitting b flat k m X
  intro j x q hq hj
  let T := (P R).ι ⋙ DerivedCategory.Plus.homologyFunctor (A) j ⋙
    etaleModuleForgetAb.{0,0} R (V) ⋙ smallEtaleStalkAb x.hom
  apply (IsZero.iff_id_eq_zero (T.obj X)).mpr
  rw [← T.map_id,← ret i,T.map_comp,(res j x q hq hj).eq_zero_of_tgt (T.map (u i)),zero_comp]

variable (trR : HasVectorPerverseTruncations k m R) (trS : HasVectorPerverseTruncations k m S)

include b trR trS in
/-- Finite free scalar extension preserves perverse lower bounds. -/
theorem vectorLowerOrthogonal_freeExtend (X : (P R).FullSubcategory) (t : ℤ)
    (low : (vectorUpperCondition k m R t).rightOrthogonal X) :
    (vectorUpperCondition k m S t).rightOrthogonal ((L).obj X) := by
  apply (vectorLowerOrthogonal_flatRestrict_iff _ k m flat trR trS _ t).mp
  obtain ⟨u,v,_,total⟩ := boundedConstructible_freeCoefficientSplitting b flat k m X
  intro Y f upper
  rw [← Category.comp_id f,← total,Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [← Category.assoc,low (f ≫ v i) upper,zero_comp]

include b trR trS in
/-- For positive free rank, extension also reflects lower perversity. -/
theorem vectorLowerOrthogonal_freeExtend_iff (i : Fin d) (X : (P R).FullSubcategory) (t : ℤ) :
    (vectorUpperCondition k m S t).rightOrthogonal ((L).obj X) ↔
      (vectorUpperCondition k m R t).rightOrthogonal X := by
  refine ⟨fun low ↦ ?_,vectorLowerOrthogonal_freeExtend b flat k m trR trS X t⟩
  obtain ⟨u,v,ret,_⟩ := boundedConstructible_freeCoefficientSplitting b flat k m X
  have res := vectorLowerOrthogonal_flatRestrict _ flat k m _ t low
  intro Y f upper
  rw [← Category.comp_id f,← ret i,← Category.assoc,res (f ≫ u i) upper,zero_comp]

end DimensionGrowth.Fourier
