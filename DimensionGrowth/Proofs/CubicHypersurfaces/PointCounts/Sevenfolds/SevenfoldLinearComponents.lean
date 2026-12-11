/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ThreeSpaceLinearSweep

/-! Excluding degree-one fourfolds in the *closure* of a point fibre.
Incidence with the fixed point and containment in the original cubic
persist on the normalized pivot slice. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

def threeSpaceNoLinearFourfold (e : ThreeSpacePivot) (S : Set (Vec k 20)) : Prop :=
  ∀ U : Submodule k (Vec k 6561), finrank k U = 5 → (∃ z ∈ U, z (threeSpaceEntryIndex e 0) ≠ 0) →
    ¬(U : Set _) ⊆ zeroLocus k (vanishingIdeal k (threeSpaceMinorCone e S))

private theorem normalizedEntry_test (e : ThreeSpacePivot) (S : Set (Vec k 20))
    {z : Vec k 6561} (closed : z ∈ zeroLocus k (vanishingIdeal k (threeSpaceMinorCone e S)))
    (unit : z (threeSpaceEntryIndex e 0) = 1) (f : Poly k 20) (van : ∀ W ∈ S, eval W f = 0) :
    eval (fun j ↦ z (threeSpaceEntryIndex e j.succ)) f = 0 := by
  let a (j : Fin 20) := threeSpaceEntryIndex e j.succ
  have receive (W : Vec k 20) : threeSpaceMinorVector e W ∘ a = W :=
    funext fun j ↦ congrFun (threeSpaceMinorVector_entries e W) j.succ
  change eval (z ∘ a) f = 0
  rw [← eval_rename]
  apply threeSpaceMinorClosure_test e S closed unit
  intro W hw
  rw [eval_rename,receive,van W hw]

private theorem normalizedEntry_incidence (e : ThreeSpacePivot) (S : Set (Vec k 20))
    (p : Vec k 9) (F : Poly k 9)
    (family : ∀ W ∈ S, p ∈ chartSection e W ∧ ∀ y ∈ chartSection e W, eval y F = 0)
    {z : Vec k 6561} (closed : z ∈ zeroLocus k (vanishingIdeal k (threeSpaceMinorCone e S)))
    (unit : z (threeSpaceEntryIndex e 0) = 1) :
    let W := fun j ↦ z (threeSpaceEntryIndex e j.succ)
    p ∈ chartSection e W ∧ ∀ y ∈ chartSection e W, eval y F = 0 := by
  intro W
  constructor
  · intro j
    let f : Poly k 20 := (∑ i : Fin 4, C (p (e (.inl i))) * X (finProdFinEquiv (i,j))) - C (p (e (.inr j)))
    have test (v : Vec k 20) : eval v f = (∑ i, p (e (.inl i))*v (finProdFinEquiv (i,j))) - p (e (.inr j)) := by
      simp [f]
    exact sub_eq_zero.mp ((test W).symm.trans (normalizedEntry_test e S closed unit f
      (fun v hv ↦ (test v).trans (sub_eq_zero.mpr ((family v hv).1 j)))))
  · rw [← chartSectionMap_range]
    rintro _ ⟨h,rfl⟩
    let coordinates : Fin 9 → Poly k 20 := Sum.elim (fun i ↦ C (h i))
      (fun j ↦ ∑ i, C (h i)*X (finProdFinEquiv (i,j))) ∘ e.symm
    let f := aeval coordinates F
    have test (v : Vec k 20) : eval v f = eval (chartSectionMap e v h) F := by
      change aeval (R := k) v (aeval coordinates F) = _
      rw [comp_aeval_apply,MvPolynomial.aeval_eq_eval]
      congr 2
      funext j
      obtain ⟨j,rfl⟩ := e.surjective j
      cases j <;> simp [coordinates,chartSectionMap,chartVector,Matrix.vecMul,dotProduct,entryMatrix]
    exact (test W).symm.trans (normalizedEntry_test e S closed unit f fun v hv ↦
      (test v).trans ((family v hv).2 _ (chartVector_mem e v h)))

private theorem rankFive_pivotSlice {n : ℕ} (U : Submodule k (Vec k n)) (rank : finrank k U = 5)
    (a : Fin n) (pivot : ∃ x ∈ U, x a ≠ 0) :
    ∃ (z : Vec k n) (T : Vec k 4 →ₗ[k] Vec k n), Function.Injective T ∧
      ∀ t, z+T t ∈ U ∧ (z+T t) a = 1 := by
  obtain ⟨x,hx,nx⟩ := pivot
  let φ := (LinearMap.proj a : Vec k n →ₗ[k] k).comp U.subtype
  let x₀ : U := (x a)⁻¹ • (⟨x,hx⟩ : U)
  have unit : φ x₀ = 1 := inv_mul_cancel₀ nx
  have onto : Function.Surjective φ := fun y ↦ ⟨y • x₀,by simp [unit]⟩
  have dim := φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_self,rank] at dim
  let V := LinearMap.ker φ
  let : Module.Free k V := Module.Free.of_divisionRing k V
  let b := finBasisOfFinrankEq k V (show finrank k V = 4 by dsimp only [V]; omega)
  let T := (U.subtype.comp V.subtype).comp b.equivFun.symm.toLinearMap
  have injective : Function.Injective T := U.subtype_injective.comp (V.subtype_injective.comp b.equivFun.symm.injective)
  refine ⟨x₀,T,injective,fun t ↦ ⟨U.add_mem x₀.property (b.equivFun.symm t).val.property,?_⟩⟩
  change φ x₀ + φ (b.equivFun.symm t).val = 1
  rw [unit,show φ (b.equivFun.symm t).val = 0 from (b.equivFun.symm t).property,add_zero]

/-- Every affine point of a hypothetical projective linear fourfold meeting the pivot
would still represent a space on the original cubic through p. This is impossible,
even if p lies outside the open met by the original family. -/
theorem threeSpacePointFibre_noLinear [IsAlgClosed k] [CharZero k] (e : ThreeSpacePivot)
    (p : Vec k 9) (np : p ≠ 0) (F : Poly k 9) (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (S : Set (Vec k 20))
    (family : ∀ W ∈ S, p ∈ chartSection e W ∧ ∀ y ∈ chartSection e W, eval y F = 0) :
    threeSpaceNoLinearFourfold e S := by
  intro U rank pivot sub
  obtain ⟨z,T,injective,slice⟩ := rankFive_pivotSlice U rank _ pivot
  let W (j : Fin 20) := z (threeSpaceEntryIndex e j.succ)
  let A : Vec k 4 →ₗ[k] Vec k 20 := LinearMap.pi fun j ↦ (LinearMap.proj (threeSpaceEntryIndex e j.succ)).comp T
  have closed (t : Vec k 4) : z+T t ∈ zeroLocus k (vanishingIdeal k (threeSpaceMinorCone e S)) := sub (slice t).1
  have pivotOne (t : Vec k 4) : (z+T t) (threeSpaceEntryIndex e 0) = 1 := (slice t).2
  have extract (t : Vec k 4) : (fun j : Fin 20 ↦ (z+T t) (threeSpaceEntryIndex e j.succ)) = W+A t := rfl
  have linear (t : Vec k 4) : threeSpaceMinorVector e (W+A t) = z+T t := by
    rw [← extract t]
    exact threeSpaceMinorClosure_realized e S (closed t) (pivotOne t)
  have inj : Function.Injective A := by
    intro t v eq
    have same := congrArg (fun a : Vec k 20 ↦ threeSpaceMinorVector e (W+a)) eq
    exact injective (add_left_cancel ((linear t).symm.trans (same.trans (linear v))))
  have actual (t : Vec k 4) : p ∈ chartSection e (W+A t) ∧ ∀ y ∈ chartSection e (W+A t), eval y F = 0 := by
    rw [← extract t]
    exact normalizedEntry_incidence e S p F family (closed t) (pivotOne t)
  exact threeSpaceLinear_notOnCubic e p np F hom irr W A inj z T linear (fun t ↦ (actual t).1)
    (fun t ↦ (actual t).2)

end DimensionGrowth
