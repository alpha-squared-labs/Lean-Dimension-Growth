/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPlaneCurveReduction
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.InnerProjectionGenericFibres
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveComponents

/-! The finite error from restricting an irreducible plane curve to a
constructible subset. All cardinality bounds are uniform in the field. -/
@[expose] public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

def affinePlaneZeros {K : Type} [Field K] (P : Poly K 2) : Set (Vec K 2) :=
  {x | eval x P=0}

theorem affinePlaneZeros_complexity {K : Type} [Field K] {P : Poly K 2} {d : ℕ}
    (deg : P.totalDegree≤d) : complexity (affinePlaneZeros P) (2+(d+1)+1) := by
  let Z : Chart K 2 := ⟨[P],[]⟩
  have bound : Z.bounded (d+1) := by simpa [Z,Chart.bounded] using deg.trans (Nat.le_succ d)
  simpa [Z,affinePlaneZeros,Chart.carrier] using Chart.complexity_carrier bound

private theorem planeZeros_eq_locus {K : Type} [Field K] (P : Poly K 2) :
    affinePlaneZeros P=zeroLocus K (Ideal.span {P}) := by
  ext x
  simp [zeroLocus_span,affinePlaneZeros,aeval_eq_eval]

theorem planeCurve_properCut_finite {K : Type} [Field K] [IsAlgClosed K] {P Q : Poly K 2}
    (irr : Irreducible P) (proper : ¬P∣Q) : (affinePlaneZeros P ∩ affinePlaneZeros Q).Finite := by
  let I := Ideal.span {P}
  have prime : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  have ideal : vanishingIdeal K (affinePlaneZeros P)=I := by
    rw [planeZeros_eq_locus]; exact (vanishingIdeal_zeroLocus_eq_radical _).trans prime.radical
  have dim : affineDim (affinePlaneZeros P)≤1 := affineDim_le_of_dimAtMost (hypersurface_dimAtMost (d:=1) irr.ne_zero)
  by_contra inf
  have dense := infiniteSubset_dense_in_curve (affinePlaneZeros P) _ (ideal ▸ prime) dim
    Set.inter_subset_left (show (affinePlaneZeros P ∩ affinePlaneZeros Q).Infinite from inf)
  have van : Q∈vanishingIdeal K (affinePlaneZeros P ∩ affinePlaneZeros Q) := fun _ h ↦ h.2
  rw [dense,ideal] at van
  exact proper (Ideal.mem_span_singleton.mp van)

theorem planeCurve_constructible_finite_or_cofinite {K : Type} [Field K] [IsAlgClosed K]
    {P : Poly K 2} (irr : Irreducible P) (S : Set (Vec K 2)) {b : ℕ} (cx : complexity S b)
    (sub : S⊆affinePlaneZeros P) : S.Finite ∨ (affinePlaneZeros P \ S).Finite := by
  let I := Ideal.span {P}
  have prime : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  obtain ⟨Q,off,uniform⟩ := constructible_constantOnPrimeOpen I prime ⟨b,cx⟩
  have small := planeCurve_properCut_finite irr (fun h ↦ off (Ideal.mem_span_singleton.mpr h))
  by_cases finite : S.Finite
  · exact Or.inl finite
  right
  obtain ⟨x,hx,avoid⟩ := Set.not_subset.mp (show ¬S⊆affinePlaneZeros P ∩ affinePlaneZeros Q from
    fun h ↦ finite (small.subset h))
  have openX : eval x Q≠0 := fun h ↦ avoid ⟨sub hx,h⟩
  apply small.subset
  rintro y ⟨hy,ny⟩
  refine ⟨hy,?_⟩
  by_contra openY
  exact ny ((uniform x (planeZeros_eq_locus P ▸ sub hx) openX y (planeZeros_eq_locus P ▸ hy) openY).mp hx)

theorem topTwistMaskedSum_partition {k : Type} [Field k] [Fintype k] {n : ℕ}
    (S T : Set (Vec (Alg k) n)) (P : Poly k n) (ψ : AddChar k ℂ) :
    topTwistMaskedSum S P ψ=topTwistMaskedSum (S∩T) P ψ+topTwistMaskedSum (S\T) P ψ := by
  unfold topTwistMaskedSum phaseSum
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases s : geomGrid S x <;> by_cases t : geomGrid T x <;>
    simp_all [geomGrid]

theorem topTwistMaskedSum_le_finite {k : Type} [Field k] [Fintype k] {n : ℕ}
    (S : Set (Vec (Alg k) n)) (P : Poly k n) (ψ : AddChar k ℂ) (finite : S.Finite) :
    ‖topTwistMaskedSum S P ψ‖≤S.ncard := by
  let F := curveRationalFibre finite.toFinset
  have sum_eq : topTwistMaskedSum S P ψ=∑ x∈F,ψ (eval x P) := by
    simp [F,curveRationalFibre,sum_filter,topTwistMaskedSum,phaseSum,geomGrid]
    apply sum_congr rfl
    intro x _
    by_cases h : extendVec (algebraMap k (Alg k)) x∈S
    · exact (ite_eq_left h).trans (ite_eq_left h).symm
    · exact (ite_eq_right h).trans (ite_eq_right h).symm
  rw [sum_eq]
  calc
    _ ≤ ∑ x∈F,‖ψ (eval x P)‖ := norm_sum_le ..
    _ = F.card := by simp [ψ.norm_apply]
    _ ≤ _ := by
      exact_mod_cast (curveRationalFibre_card finite.toFinset).trans_eq (Set.ncard_eq_toFinset_card S finite).symm

end DimensionGrowth
