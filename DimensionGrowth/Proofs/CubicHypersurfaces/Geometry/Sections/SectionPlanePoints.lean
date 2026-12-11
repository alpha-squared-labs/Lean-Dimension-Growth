/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldSpacePoints
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import Mathlib.Data.Set.Card.Arithmetic

/-! Plane components of a proper section of a cubic fourfold. A plane
over the algebraic closure either descends or its rational directions
span a vector space of dimension at most two. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def sectionLinearComponents (F : Poly k n) (U : Submodule k (Vec k n)) (t : ℕ) :
    Set (Submodule k (Vec k n)) :=
  {W | finrank k W = t+1 ∧ W ≤ U ∧ ∀ x ∈ W, eval x F = 0}

def sectionPlanes (F : Poly k n) (U : Submodule k (Vec k n)) := sectionLinearComponents F U 2

/-- A proper cubic section has at most three linear components of its
own dimension over the coefficient field. -/
theorem sectionLinearComponents_count [Infinite k] (F : Poly k n) (hom : F.IsHomogeneous 3)
    (U : Submodule k (Vec k n)) (t : ℕ) (rank : finrank k U = t+2) (proper : ∃ x ∈ U, eval x F ≠ 0) :
    (sectionLinearComponents F U t).Finite ∧ (sectionLinearComponents F U t).ncard ≤ 3 := by
  let E := (finBasisOfFinrankEq k U rank).equivFun.symm
  let J := U.subtype.comp E.toLinearMap
  have inj : Function.Injective J := U.subtype_injective.comp E.injective
  have imageJ : LinearMap.range J = U := by
    rw [show J = U.subtype.comp E.toLinearMap from rfl, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr E.surjective), Submodule.range_subtype]
  let G := linearPullback J F
  have nz : G ≠ 0 := by
    rintro zero
    obtain ⟨x, hx, ne⟩ := proper
    obtain ⟨v, rfl⟩ := imageJ.ge hx
    exact ne ((eval_linearPullback J v F).symm.trans (by rw [show linearPullback J F = 0 from zero, map_zero]))
  obtain ⟨finite, count⟩ := containedHyperplanes_count (d := t) (homogeneous_linearPullback J hom) nz (by decide)
  let A := {W : Submodule k (Vec k (t+2)) | finrank k W = t+1 ∧ ∀ v ∈ W, eval v G = 0}
  let push (W : Submodule k (Vec k (t+2))) := W.map J
  have sub : sectionLinearComponents F U t ⊆ push '' A := by
    rintro W ⟨dim, inside, van⟩
    have eq : (W.comap J).map J = W := Submodule.map_comap_eq_of_le (inside.trans imageJ.ge)
    have dim' := (Submodule.equivMapOfInjective J inj (W.comap J)).finrank_eq
    refine ⟨W.comap J, ⟨dim'.trans ((congrArg (fun V : Submodule k (Vec k n) ↦ finrank k V) eq).trans dim),
      fun y hy ↦ (eval_linearPullback J y F).trans (van _ hy)⟩, eq⟩
  have fin := finite.image push
  exact ⟨fin.subset sub, ((Set.ncard_le_ncard sub fin).trans (Set.ncard_image_le finite)).trans count⟩

theorem sectionPlanes_count [Infinite k] (F : Poly k n) (hom : F.IsHomogeneous 3)
    (U : Submodule k (Vec k n)) (rank : finrank k U = 4) (proper : ∃ x ∈ U, eval x F ≠ 0) :
    (sectionPlanes F U).Finite ∧ (sectionPlanes F U).ncard ≤ 3 :=
  sectionLinearComponents_count F hom U 2 rank proper

/-- The rational vectors lying in a geometric linear subspace, in the
original coordinates of the height box. -/
def rationalPart (W : Submodule (Alg k) (Vec (Alg k) n)) : Submodule k (Vec k n) where
  carrier := {x | extendVec (algebraMap k (Alg k)) x ∈ W}
  zero_mem' := by
    change extendVec (algebraMap k (Alg k)) (0 : Vec k n) ∈ W
    rw [show extendVec (algebraMap k (Alg k)) (0 : Vec k n) = 0 from funext fun _ ↦ map_zero _]
    exact W.zero_mem
  add_mem' := by
    intro x y hx hy
    change extendVec _ (x+y) ∈ W
    let ι := algebraMap k (Alg k)
    rw [show extendVec ι (x+y) = extendVec ι x + extendVec ι y from funext fun i ↦ map_add ι (x i) (y i)]
    exact W.add_mem hx hy
  smul_mem' := by
    intro a x hx
    change extendVec _ (a • x) ∈ W
    let ι := algebraMap k (Alg k)
    rw [show extendVec ι (a • x) = ι a • extendVec ι x from funext fun i ↦ map_mul ι a (x i)]
    exact W.smul_mem (ι a) hx

theorem baseSpace_rationalPart_le (W : Submodule (Alg k) (Vec (Alg k) n)) :
    baseSpace (rationalPart W) ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  exact hx

theorem geometricSpace_rationalPart {t : ℕ} (W : Submodule (Alg k) (Vec (Alg k) n))
    (dim : finrank (Alg k) W = t+1) : finrank k (rationalPart W) ≤ t ∨
      finrank k (rationalPart W) = t+1 ∧ baseSpace (rationalPart W) = W := by
  have sub := baseSpace_rationalPart_le W
  have rank := Submodule.finrank_mono sub
  rw [baseSpace_finrank, dim] at rank
  by_cases low : finrank k (rationalPart W) ≤ t
  · exact Or.inl low
  · have eq : finrank k (rationalPart W) = t+1 := by omega
    exact Or.inr ⟨eq, Submodule.eq_of_le_of_finrank_eq sub ((baseSpace_finrank _).trans (eq.trans dim.symm))⟩

theorem geometricPlane_rationalPart (W : Submodule (Alg k) (Vec (Alg k) n)) (dim : finrank (Alg k) W = 3) :
    finrank k (rationalPart W) ≤ 2 ∨ finrank k (rationalPart W) = 3 ∧ baseSpace (rationalPart W) = W :=
  geometricSpace_rationalPart (t := 2) W dim

/-- In a proper cubic section omit the rational linear components of
height at most B. All the others together cost O(B^t) in dimension t. -/
theorem remainingSectionLinearPoints (K : Type) [Field K] [NumberField K] (n t : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ (F : Poly (Alg K) n) (U : Submodule (Alg K) (Vec (Alg K) n)),
      F.IsHomogeneous 3 → finrank (Alg K) U = t+2 → (∃ z ∈ U, eval z F ≠ 0) → ∀ B : ℝ, 1 ≤ B →
      CardBound (atHeight {x : Point K n | ∃ W ∈ sectionLinearComponents F U t,
        (finrank K (rationalPart W) ≤ t ∨ B < planeHeight (rationalPart W)) ∧
          extendVec (algebraMap K (Alg K)) x.rep ∈ W} B) (C*B^t) := by
  classical
  obtain ⟨a, ha, small⟩ := geometricLinearSpace_height_count K
  obtain ⟨b, hb, planes⟩ := linearSpacePoint_height_count K n t
  let A := max (a^t) (2*b)
  have hA : 1 ≤ A := (one_le_pow₀ ha : 1 ≤ a^t).trans (le_max_left ..)
  refine ⟨3*A, one_le_mul_of_one_le_of_one_le (by norm_num) hA, ?_⟩
  intro F U hom dim proper B hB
  obtain ⟨finite, num⟩ := sectionLinearComponents_count F hom U t dim proper
  let T := {W ∈ sectionLinearComponents F U t | finrank K (rationalPart W) ≤ t ∨ B < planeHeight (rationalPart W)}
  have ft : T.Finite := finite.subset (fun _ h ↦ h.1)
  let _ := ft.fintype
  have size : (Fintype.card T : ℝ) ≤ 3 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact_mod_cast (Set.ncard_le_ncard (show T ⊆ sectionLinearComponents F U t from fun _ h ↦ h.1) finite).trans num
  let pts (W : T) := atHeight (linearPoints (rationalPart W.val)) B
  have each (W : T) : CardBound (pts W) (A*B^t) := by
    let V := rationalPart W.val
    rcases geometricSpace_rationalPart (t := t) W.val W.property.1.1 with low | ⟨rank, _⟩
    · have sub : pts W ⊆ atHeight {q : Point K n | extendVec (algebraMap K (Alg K)) q.rep ∈ baseSpace V} B :=
        fun q h ↦ ⟨Submodule.subset_span ⟨q.rep, h.1, rfl⟩, h.2⟩
      refine ((small n (Alg K) (baseSpace V) B hB).subset sub).weaken ?_
      rw [baseSpace_finrank]
      exact (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le ha hB) low).trans
        ((mul_pow a B t).trans_le (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
    · have large := W.property.2.resolve_left (by omega)
      refine (planes V rank B hB).weaken ?_
      have cubic : B^(t+1) / planeHeight V ≤ B^t := (div_le_iff₀ (Height.mulHeight_pos _)).mpr (calc
        B^(t+1) = B^t*B := pow_succ ..
        _ ≤ _ := mul_le_mul_of_nonneg_left large.le (by positivity))
      calc
        _ ≤ b*(B^t+B^t) := mul_le_mul_of_nonneg_left (add_le_add_right cubic _) (zero_le_one.trans hb)
        _ = (2*b)*B^t := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  refine (cardBound_of_finite_cover _ pts ?_ each).weaken ?_
  · rintro q ⟨⟨W, hW, keep, inside⟩, height⟩
    exact ⟨⟨W, hW, keep⟩, inside, height⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right size (mul_nonneg (zero_le_one.trans hA) (by positivity))

theorem remainingSectionPlanePoints (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1 : ℝ), ∀ (F : Poly (Alg K) 6) (U : Submodule (Alg K) (Vec (Alg K) 6)),
      F.IsHomogeneous 3 → finrank (Alg K) U = 4 → (∃ z ∈ U, eval z F ≠ 0) → ∀ B : ℝ, 1 ≤ B →
      CardBound (atHeight {x : Point K 6 | ∃ W ∈ sectionPlanes F U,
        (finrank K (rationalPart W) ≤ 2 ∨ B < planeHeight (rationalPart W)) ∧
          extendVec (algebraMap K (Alg K)) x.rep ∈ W} B) (C*B^2) :=
  remainingSectionLinearPoints K 6 2

end DimensionGrowth
