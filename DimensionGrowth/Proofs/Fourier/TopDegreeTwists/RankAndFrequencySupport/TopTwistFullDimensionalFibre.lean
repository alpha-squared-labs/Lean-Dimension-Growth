/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.Curves.TopTwistAffineLines
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistExceptionalLocus
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SpanningSectionOpen
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointDiagonal
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Full-dimensional constructible fibres of `Claim.topDegreeTwists`. Their omitted points have
codimension at least one. The phase on the full grid is the polynomial
specialized at the original ground-field parameter and frequency. -/
public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem fullMask_complement {K : Type} [Field K] [Infinite K] {n b : ℕ}
    {U : Set (Vec K (n+1))} (size : complexity U b) (dim : affineDim U=(n+1:ℕ)) :
    dimAtMost Uᶜ n := by
  obtain ⟨A,nA,inside⟩ := principalOpen_of_denseConstructible ⟨b,size⟩ (by
    intro P nz
    by_contra! van
    have d := (affineDim_mono (T:={x | eval x P=0}) van).trans
      (affineDim_le_of_dimAtMost (hypersurface_dimAtMost nz))
    rw [dim] at d
    exact (Nat.not_succ_le_self n) (by exact_mod_cast d))
  apply dimAtMost_of_affineDim_le
  apply (affineDim_mono (T:={x | eval x A=0}) ?_).trans
    (affineDim_le_of_dimAtMost (hypersurface_dimAtMost nA))
  exact fun x hx ↦ not_not.mp (fun h ↦ hx (inside x h))

private def groundPhase {k : Type} [Field k] {p n m : ℕ} (T : Twists k p n m)
    (z : Vec k p) (w : Vec k m) : Poly k n :=
  let g := aeval (Fin.append (MvPolynomial.C ∘ z) (X : Fin n → Poly k n))
  g T.phase + ∑ i,MvPolynomial.C (w i)*g (T.outputs i)

private theorem groundPhase_eval {k K : Type} [Field k] [Field K] {p n m : ℕ}
    (T : Twists k p n m) (z : Vec k p) (w : Vec k m) (ι : k →+* K) (x : Vec K n) :
    eval x (map ι (groundPhase T z w)) =
      eval (Fin.append (ι ∘ z) x) (map ι T.phase) +
        dot (ι ∘ w) (fun i ↦ eval (Fin.append (ι ∘ z) x) (map ι (T.outputs i))) := by
  let g := Fin.append (MvPolynomial.C ∘ z) (X : Fin n → Poly k n)
  have freeze (P : Poly k (p+n)) : eval x (map ι (aeval g P)) =
      eval (Fin.append (ι ∘ z) x) (map ι P) := by
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add A B h i => simp only [map_add,h,i]
    | mul_X A i h =>
      simp only [map_mul,h,aeval_X,map_X,eval_X]
      cases i using Fin.addCases <;> simp [g,-Fin.natAdd_eq_addNat]
  change eval x (map ι (aeval g T.phase + ∑ i,MvPolynomial.C (w i)*aeval g (T.outputs i)))=_
  simp only [map_add,map_sum,map_mul,freeze,map_C,eval_C,dot,Function.comp_apply]

private theorem groundPhase_degree {k : Type} [Field k] {p n m b : ℕ}
    (T : Twists k p n m) (size : T.size b) (z : Vec k p) (w : Vec k m) :
    (groundPhase T z w).totalDegree≤b := by
  let g := Fin.append (MvPolynomial.C ∘ z) (X : Fin n → Poly k n)
  have freeze (P : Poly k (p+n)) : (aeval g P).totalDegree≤P.totalDegree :=
    (totalDegree_aeval_le (D:=1) P (f:=g) (fun i _ ↦ by cases i using Fin.addCases <;> simp [g])).trans_eq (mul_one _)
  apply (totalDegree_add ..).trans (max_le ((freeze _).trans size.1) _)
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul ..).trans (by simpa using (freeze _).trans (size.2.1 i))

/-- On the full-dimensional fibres the exceptional set of full-dimensional
constant levels gives the exact `Claim.topDegreeTwists` generic estimate with uniform constant.
Neither the compact cohomology of the fibre nor a Fourier support theorem is
required for this branch. -/
theorem topTwist_fullDimensionalSaving (b : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (k : Type) [Field k] [Fintype k], b<ringChar k →
    ∀ (p n m : ℕ) (T : Twists k p (n+1) m) (ψ : AddChar k ℂ), ψ≠1 → T.unit=1 → T.size b →
    ∀ (z : Vec k p) (w : Vec k m), let ι := algebraMap k (Alg k)
      let z' := extendVec ι z
      affineDim (T.domain z')=(n+1:ℕ) → extendVec ι w∉T.levelExceptions (n+1) z' →
      ‖extensionSum T.family (Algebra.ofId k (Alg k)) ψ (Fin.append z w)‖ ≤
        C * residueSize k^(((n+1:ℕ):ℝ)-1/2) := by
  choose d compl using fun n ↦ constructibleComplement_bound (n+1) b
  choose c grid using fun n ↦ finiteFieldConstructible_count (d n) (n+1)
  let M := ∑ j∈Finset.range (b+1), |c j|
  have mpos : 0≤M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨b+M+1,by positivity,?_⟩
  intro k _ _ large p n m T ψ nt unit size z w ι z' dim out
  let w' := extendVec ι w
  let P := groundPhase T z w
  have read (x : Vec k (n+1)) : eval x P=eval (Fin.append z x) T.phase +
      dot w (fun i ↦ eval (Fin.append z x) (T.outputs i)) := by
    simpa [P] using groundPhase_eval T z w (RingHom.id k) x
  have geo (x : Vec (Alg k) (n+1)) : eval x (geometric P)=
      eval (Fin.append z' x) (geometric T.phase)+dot w' (T.D z' x) :=
    groundPhase_eval T z w ι x
  have dp : 0<P.totalDegree := by
    by_contra! low
    have constant := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero low)
    apply out
    change ∃ a,affineDim {x | x∈T.family.domain (Fin.append z' w') ∧ T.family.value (Fin.append z' w') x=a}=_
    refine ⟨ι (P.coeff 0),?_⟩
    convert dim using 2
    ext x
    have hz : front (Fin.append z' w')=z' := funext (Fin.append_left z' w')
    have hw : back (Fin.append z' w')=w' := funext (Fin.append_right z' w')
    have eq := (geo x).symm
    rw [constant] at eq
    have eq' : eval (Fin.append z' x) (geometric T.phase)+dot w' (T.D z' x)=ι (P.coeff 0) := eq.trans (by simp [geometric,ι])
    simp only [Twists.family,hz,hw,eq',Set.mem_ofPred_eq,and_true]
  have bound := groundPhase_degree T size z w
  let U := T.domain z'
  let S : Set (Vec k (n+1)) := {x | geomGrid U x}
  let q := residueSize k
  let scale := q^(((n+1:ℕ):ℝ)-1/2)
  have qp : 1≤q := by
    change (1:ℝ)≤(Fintype.card k:ℝ)
    exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  have xcap := T.baseFibre_complexity size z'
  have mask := (grid n k Uᶜ n (compl n (Alg k) U xcap) (fullMask_complement xcap dim)).2
  have cost : c n ≤ M := (le_abs_self _).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (c j))
    (show n∈Finset.range (b+1) from Finset.mem_range.mpr (by have := xcap.1; omega)))
  have lower : q^n ≤ scale := by
    rw [←Real.rpow_natCast q n]
    apply Real.rpow_le_rpow_of_exponent_le qp
    push_cast; linarith
  let f (x : Vec k (n+1)) := eval x P
  have error : ‖phaseSum ψ Sᶜ f‖≤M*scale :=
    (endpointPhaseSum_le_card ..).trans (mask.trans ((mul_le_mul_of_nonneg_right cost (pow_nonneg (by linarith) n)).trans
      (mul_le_mul_of_nonneg_left lower mpos)))
  have main : ‖phaseSum ψ Set.univ f‖≤b*scale :=
    (topTwist_fullGridPolynomial P dp (bound.trans_lt large) ψ nt).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le _ _).trans bound) (Real.rpow_nonneg (by linarith) _))
  have split : phaseSum ψ S f+phaseSum ψ Sᶜ f=phaseSum ψ Set.univ f := by
    simp only [phaseSum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases h : x∈S <;> simp [h]
  rw [polynomialTwists_trace T unit]
  change ‖phaseSum ψ S _‖≤_
  simp_rw [←read]
  change ‖phaseSum ψ S f‖≤(b+M+1)*scale
  rw [eq_sub_of_add_eq split]
  exact (norm_sub_le ..).trans ((add_le_add main error).trans (by nlinarith [Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one qp) (((n+1:ℕ):ℝ)-1/2)]))

/-- The only remaining numerical row of `Claim.topDegreeTwists` concerns positive-dimensional
fibres of strictly smaller dimension than their affine ambient space. -/
def TopTwistProperFibreSaving : Prop :=
  ∀ b : ℕ, ∃ (d p₀ : ℕ) (C : ℝ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k],
    p₀<ringChar k → ∀ (p n m : ℕ) (T : Twists k p n m) (ψ : AddChar k ℂ),
    ψ≠1 → T.unit=1 → T.size b → T.finiteFibres → ∀ e : ℕ, 0<e → e<n →
    ∃ E : Vec (Alg k) p → Set (Vec (Alg k) m), complexity (joint E) d ∧
      (∀ z, affineDim (T.domain z)=e → codimAtLeast (E z) e) ∧
      ∀ (z : Vec k p) (w : Vec k m), let ι := Algebra.ofId k (Alg k)
        let z' := extendVec ι.toRingHom z
        affineDim (T.domain z')=e → extendVec ι.toRingHom w∉E z' →
        ‖extensionSum T.family ι ψ (Fin.append z w)‖ ≤ C*residueSize k^((e:ℝ)-1/2)

/-- Both the everywhere estimate and the entire full-dimensional generic
estimate of `Claim.topDegreeTwists` are unconditional. The equivalence retains the original
uniform quantifiers on the exceptional loci of the proper fibres. -/
theorem topDegreeTwists_iff_properFibreSaving : Claim.topDegreeTwists ↔ TopTwistProperFibreSaving := by
  constructor
  · intro claim b
    obtain ⟨d,p₀,C,pos,work⟩ := claim b
    refine ⟨d,p₀,C,pos,?_⟩
    intro k _ _ large p n m T ψ nt unit size finite e ep _
    obtain ⟨E,cx,cod,est⟩ := work k large p n m T ψ nt unit size finite e ep
    exact ⟨E,cx,cod,fun z w dim out ↦ (est z w dim).2 out⟩
  intro proper b
  obtain ⟨d,p₀,C,pos,work⟩ := proper b
  obtain ⟨A,_,all⟩ := topTwist_trivialBound b
  obtain ⟨D,_,full⟩ := topTwist_fullDimensionalSaving b
  obtain ⟨l,complex⟩ := topTwist_levelComplexity b
  let B := max C (max A D)
  have cB : C≤B := le_max_left ..
  have aB : A≤B := (le_max_left ..).trans (le_max_right ..)
  have dB : D≤B := (le_max_right ..).trans (le_max_right ..)
  refine ⟨max d l,max p₀ b,B,pos.trans_le cB,?_⟩
  intro k _ _ large p n m T ψ nt unit size finite e ep
  have qnn : 0≤residueSize k := Nat.cast_nonneg _
  have crude (z : Vec k p) (w : Vec k m) := all k p n m T ψ size unit z w e
  by_cases properDim : e<n
  · obtain ⟨E,cx,cod,est⟩ := work k ((le_max_left ..).trans_lt large) p n m T ψ nt unit size finite e ep properDim
    refine ⟨E,cx.enlarge (le_max_left ..),cod,?_⟩
    intro z w ι z' dim
    exact ⟨(crude z w dim).trans (mul_le_mul_of_nonneg_right aB (pow_nonneg qnn _)),fun out ↦
      (est z w dim out).trans (mul_le_mul_of_nonneg_right cB (Real.rpow_nonneg qnn _))⟩
  refine ⟨T.levelExceptions e,(complex k p n m T size e).enlarge (le_max_right ..),
    fun z dim ↦ T.levelExceptions_codimension size finite z dim ep,?_⟩
  intro z w ι z' dim
  refine ⟨(crude z w dim).trans (mul_le_mul_of_nonneg_right aB (pow_nonneg qnn _)),?_⟩
  intro out
  have ambient := (affineDim_mono (Set.subset_univ (T.domain z'))).trans_eq (affineDim_univ n)
  rw [dim] at ambient
  have en : e≤n := by exact_mod_cast ambient
  obtain rfl : e=n := by omega
  cases e with
  | zero => omega
  | succ n =>
    exact (full k ((le_max_right ..).trans_lt large) p n m T ψ nt unit size z w dim out).trans
      (mul_le_mul_of_nonneg_right dB (Real.rpow_nonneg qnn _))

end DimensionGrowth
