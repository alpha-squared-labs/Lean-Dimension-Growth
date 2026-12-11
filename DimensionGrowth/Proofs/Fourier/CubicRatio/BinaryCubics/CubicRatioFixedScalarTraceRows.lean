/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioRankGraph
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightTrace
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! At a fixed nonzero scalar in the zero-centre calculation of the count with a plane in the base,
the weights of `Claim.cubicRatio` bound the original ground-field sum in its actual linear
and ratio frequencies. -/
public noncomputable section
namespace DimensionGrowth.CubicRatio
open MvPolynomial
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The top-weight locus has dimension at most one. Outside it the original
sum saves half a power, including on the last hyperplane. In the ternary
case the complement of the high-degree locus saves a full power. -/
theorem fixedScalarTraceStrata (H : EtaleData) (ratio : Claim.cubicRatio H)
    (trace : Claim.traceAndWeights H) (betti : Claim.uniformBetti H) :
    ∃ (p₀ b : ℕ) (A : ℝ), 0 < A ∧ ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (m : ℕ), m = 2 ∨ m = 3 → ∀ (C : Poly k m) (U : k) (ψ : AddChar k ℂ),
      U ≠ 0 → ψ ≠ 1 → C.IsHomogeneous 3 → Squarefree (geometric C) → effective C = m →
      let P := ratioPhase C U
      let S := {z | H.weightRank P ψ z (2*m) (2*m) ≠ 0}
      let D := {z | ∃ i ≥ 5, H.rank P ψ z i ≠ 0}
      let j := Algebra.ofId k (Alg k)
      complexity S b ∧ dimAtMost S 1 ∧ (∀ z ∈ S, z (Fin.last m) = 0) ∧
      (m = 3 → complexity D b ∧ codimAtLeast D 1) ∧
      ∀ z : Vec k (m+1), let s := ‖extensionSum P j ψ z‖
        s ≤ A * residueSize k ^ m ∧
        (extendVec j.toRingHom z ∉ S → s ≤ A * residueSize k ^ ((m:ℝ)-1/2)) ∧
        (m = 3 → extendVec j.toRingHom z ∉ D → s ≤ A * residueSize k ^ 2) := by
  obtain ⟨p,b,R,pos,L⟩ := ratio
  obtain ⟨T,t,total⟩ := betti 14
  obtain ⟨B,q,degreeBound⟩ := extensionSum_of_geometricRank H trace betti 14
  let A : ℝ := max R (max T B)
  refine ⟨p+t+q+2,b,A,pos.trans_le (le_max_left ..),?_⟩
  intro k _ _ large m hm C U ψ unit nt hom sq ess P S D j
  obtain ⟨cut,complex,dim,last,high,all⟩ := L k (by omega) m hm C U ψ unit nt hom sq ess
  refine ⟨complex,dim,last,high,?_⟩
  have size : P.bounded 14 := by
    obtain ⟨W,V,N,rest⟩ := phase_bounded C hom.totalDegree_le U
    have le : (m+1)+(m+1)+1+4+1 ≤ 14 := by omega
    exact ⟨W.enlarge le,V.enlarge le,N.enlarge le,rest⟩
  have odd : ringChar k ≠ 2 := by omega
  have defined := phase_definedOver C U
  have mono {c : ℝ} (le : c ≤ A) {x : ℝ} (nonneg : 0 ≤ x) : c*x ≤ A*x :=
    mul_le_mul_of_nonneg_right le nonneg
  intro z s
  refine ⟨(all z).trans (mono (le_max_left ..) (pow_nonneg (Nat.cast_nonneg _) _)),?_,?_⟩
  · intro absent
    let i := 2*m
    have noWeight : H.weightRank P ψ (extendVec j.toRingHom z) i (i:ℤ) = 0 := not_ne_iff.mp absent
    have weights := ((trace k _ _ P ψ odd defined ⟨14,size⟩ nt k j z).1 i).2.2.1 (i:ℤ)
    have filtered := Multiset.card_eq_zero.mp (weights.symm.trans noWeight)
    simp only [Int.cast_natCast] at filtered
    have err := extensionSum_topWeight_error H trace P ψ odd defined ⟨14,size⟩ nt j z i (cut _)
    rw [topWeightTrace,filtered,Multiset.sum_zero,mul_zero,zero_sub,norm_neg] at err
    have count := (total k _ _ P ψ (by omega) size nt (extendVec j.toRingHom z)).1
    have e : ((i:ℝ)-1)/2 = (m:ℝ)-1/2 := by dsimp [i]; push_cast; ring
    rw [e] at err
    exact err.trans (mono ((show (_:ℝ) ≤ (T:ℝ) by exact_mod_cast count).trans
      ((le_max_left ..).trans (le_max_right ..))) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · intro _ absent
    have upper (i : ℕ) (hi : 4 < i) : H.rank P ψ (extendVec j.toRingHom z) i = 0 :=
      not_ne_iff.mp fun live ↦ absent ⟨i,by omega,live⟩
    have estimate := (degreeBound k _ _ P ψ (by omega) odd defined size nt k j z).1 4 upper
    have bound : s ≤ (B:ℝ)*residueSize k^2 := by convert estimate using 1; norm_num
    exact bound.trans (mono ((le_max_right ..).trans (le_max_right ..)) (sq_nonneg _))

/-- The fixed-scalar binary and ternary frequency tables of `Claim.planeInBase`, before
the free-coordinate factor and the pullback to displacements and frequencies. -/
theorem fixedScalarTraceRows (H : EtaleData) (ratio : Claim.cubicRatio H)
    (trace : Claim.traceAndWeights H) (betti : Claim.uniformBetti H) :
    ∃ (p₀ b : ℕ) (A : ℝ), 0 < A ∧ ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (m : ℕ), m = 2 ∨ m = 3 → ∀ (C : Poly k m) (U : k) (ψ : AddChar k ℂ),
      U ≠ 0 → ψ ≠ 1 → C.IsHomogeneous 3 → Squarefree (geometric C) → effective C = m →
      rows (extensionSum (ratioPhase C U) (Algebra.ofId k (Alg k)) ψ)
        (if m = 2 then [(3/2,0),(2,2)] else [(2,0),(5/2,1),(3,3)]) b A := by
  obtain ⟨p,b,A,pos,strata⟩ := fixedScalarTraceStrata H ratio trace betti
  refine ⟨p,max b 5,A,pos,?_⟩
  intro k _ _ large m hm C U ψ unit nt hom sq ess
  let P := ratioPhase C U
  let S := {z | H.weightRank P ψ z (2*m) (2*m) ≠ 0}
  let D := {z | ∃ i ≥ 5, H.rank P ψ z i ≠ 0}
  let supports (a : ℝ × ℕ) : Set (Vec (Alg k) (m+1)) :=
    if a.2 = m then S else if a.2 = 1 then D else Set.univ
  obtain ⟨cx,dim,_,high,bounds⟩ := strata k large m hm C U ψ unit nt hom sq ess
  have whole : complexity (Set.univ : Set (Vec (Alg k) (m+1))) (max b 5) ∧
      codimAtLeast (Set.univ : Set (Vec (Alg k) (m+1))) 0 := by
    let chart : Chart (Alg k) (m+1) := ⟨[],[]⟩
    refine ⟨⟨by omega,[chart],by simp,by simp [chart,Chart.bounded],by simp [chart,Chart.carrier]⟩,?_⟩
    exact Or.inr ⟨by omega,(affineDim_univ (m+1)).le⟩
  have top : complexity S (max b 5) ∧ codimAtLeast S m := by
    refine ⟨cx.enlarge (le_max_left ..),Or.inr ⟨by omega,?_⟩⟩
    simpa using affineDim_le_of_dimAtMost (d:=1) dim
  refine ⟨supports,?_,?_⟩
  · intro a ha
    rcases hm with rfl | rfl
    · obtain rfl | rfl : a = (3/2,0) ∨ a = (2,2) := by simpa using ha
      · exact whole
      · exact top
    · obtain rfl | rfl | rfl : a = (2,0) ∨ a = (5/2,1) ∨ a = (3,3) := by simpa using ha
      · exact whole
      · exact ⟨(high rfl).1.enlarge (le_max_left ..),(high rfl).2⟩
      · exact top
  · intro z
    let x := extendVec (algebraMap k (Alg k)) z
    by_cases hit : x ∈ S
    · refine ⟨((m:ℝ),m),?_,by simpa [supports] using hit,?_⟩
      · rcases hm with rfl | rfl <;> norm_num
      · rw [Real.rpow_natCast]
        exact (bounds z).1
    · rcases hm with rfl | rfl
      · refine ⟨(3/2,0),by norm_num,Set.mem_univ _,?_⟩
        convert (bounds z).2.1 hit using 1; norm_num
      · by_cases rank : x ∈ D
        · refine ⟨(5/2,1),by norm_num,rank,?_⟩
          convert (bounds z).2.1 hit using 1; norm_num
        · refine ⟨(2,0),by norm_num,Set.mem_univ _,?_⟩
          simpa using (bounds z).2.2 rfl rank

end DimensionGrowth.CubicRatio
