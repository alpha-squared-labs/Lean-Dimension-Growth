/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilFrequencySupports
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! The regular-centre plane estimates for large regular binary pencils use quadratic-twist
support, trace and uniform Betti bounds on the same realization. -/
public noncomputable section
open scoped Classical
namespace DimensionGrowth.Pencil

/-- Fourier rank support for quadratic twists controls the joint complexity and every
fixed-parameter codimension. Only the strata of source dimension zero, one, and two occur. Above
degree four the required codimension is larger than the entire normal-frequency plane. -/
theorem normalFrequencyBounds_of_twisted (H : EtaleData) (twist : Claim.quadraticTwistSupport H)
    (trace : Claim.traceAndWeights H) (betti : Claim.uniformBetti H) (b : ℕ) :
    normalFrequencyBounds b := by
  obtain ⟨D,p₁,twisted⟩ := twist b
  obtain ⟨c,p₂,estimate⟩ := extensionSum_of_geometricRank H trace betti b
  let sizeThree := D+D+D
  refine ⟨sizeThree+sizeThree,max 2 (max p₁ p₂),(c:ℝ)+1,by positivity,?_⟩
  intro k _ _ char p n T ψ nt size finite dims j pos two
  have odd : ringChar k ≠ 2 := ne_of_gt ((le_max_left ..).trans_lt char)
  have thresh := (le_max_right ..).trans_lt char
  have support := twisted k ((le_max_left ..).trans_lt thresh) p n 2 T ψ nt size (by simp) finite
  let Z (e i : ℕ) := joint fun u ↦ {w | affineDim (T.domain u) = e ∧ H.rank T.family ψ (Fin.append u w) i ≠ 0}
  let R (i : ℕ) := Z 0 i ∪ Z 1 i ∪ Z 2 i
  have cx (i : ℕ) : complexity (R i) sizeThree :=
    complexity_union_add (complexity_union_add (support 0 i).1 (support 1 i).1) (support 2 i).1
  have mem (u : Vec (Alg k) p) (w : Vec (Alg k) 2) (e i : ℕ) :
      Fin.append u w ∈ Z e i ↔ affineDim (T.domain u) = e ∧ H.rank T.family ψ (Fin.append u w) i ≠ 0 := by
    simp [Z,joint,Fin.append_left,Fin.append_right]
  have inRank (u : Vec (Alg k) p) (w : Vec (Alg k) 2) (e i : ℕ) (dim : affineDim (T.domain u)=e)
      (small : e≤2) (nz : H.rank T.family ψ (Fin.append u w) i ≠ 0) : Fin.append u w ∈ R i := by
    have h := (mem u w e i).mpr ⟨dim,nz⟩
    rcases (show e=0 ∨ e=1 ∨ e=2 by omega) with rfl | rfl | rfl
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have cod (i : ℕ) (high : 2+j ≤ i) (u : Vec (Alg k) p) :
      codimAtLeast {w | Fin.append u w ∈ R i} j := by
    have atDim (e : ℕ) (small : e≤2) : codimAtLeast {w | Fin.append u w ∈ Z e i} j := by
      by_cases dim : affineDim (T.domain u)=e
      · exact codim_subset (fun w h ↦ ((mem u w e i).mp h).2) ((support e i).2 u dim).1 (by omega)
      · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun w h ↦ dim ((mem u w e i).mp h).1)
    exact codimAtLeast_union (codimAtLeast_union (atDim 0 (by decide)) (atDim 1 (by decide))) (atDim 2 le_rfl)
  let S := R (2+j) ∪ R 4
  refine ⟨S,complexity_union_add (cx _) (cx _),fun u ↦ codimAtLeast_union (cod _ le_rfl u) (cod 4 (by omega) u),?_⟩
  intro z good
  let ι := Algebra.ofId k (Alg k)
  let y := extendVec ι.toRingHom z
  let u := front (n:=2) y
  let w := back (m:=p) y
  have app : Fin.append u w=y := Fin.append_castAdd_natAdd
  rcases dims u with empty | ⟨e,dim,small⟩
  · have vanish : extensionSum T.family ι ψ z=0 := by
      have none : T.family.domain y=∅ := empty
      unfold extensionSum
      apply Finset.sum_eq_zero
      intro x _
      apply ite_eq_right
      change extendVec ι.toRingHom x ∉ T.family.domain y
      rw [none]
      exact Set.notMem_empty _
    rw [vanish,norm_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have atMost : e≤2 := by exact_mod_cast small
  have high (i : ℕ) (hi : j+1 < i) : H.rank T.family ψ y i=0 := by
    by_contra nz
    rw [←app] at nz
    by_cases far : 4 < i
    · rcases ((support e i).2 u dim).1 with none | ⟨bound,_⟩
      · exact Set.eq_empty_iff_forall_notMem.mp none w nz
      · omega
    have inside := inRank u w e i dim atMost nz
    rw [app] at inside
    rcases (show i=2+j ∨ i=4 by omega) with rfl | rfl
    · exact good (Or.inl inside)
    · exact good (Or.inr inside)
  have bound := (estimate k _ n T.family ψ ((le_max_right ..).trans_lt thresh) odd size.2.2.2.2 size.2.2.2.1 nt k ι z).1 _ high
  simpa only [Nat.cast_add,Nat.cast_one] using bound.trans (mul_le_mul_of_nonneg_right
    (show (c:ℝ)≤c+1 by linarith) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end DimensionGrowth.Pencil
