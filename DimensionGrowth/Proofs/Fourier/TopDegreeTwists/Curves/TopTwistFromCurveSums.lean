/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.Curves.TopTwistCurveInduction
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistFullDimensionalFibre
import all DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistFullDimensionalFibre

/-! The top-degree twist estimate from scalar cancellation on constructible curves. The constants
for all ambient and fibre dimensions are chosen before the residue field, and the exceptional
frequencies are the geometric constant-level locus. -/
public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

/-- The canonical scalar estimate in every positive dimension is equivalent
to its one-dimensional case. -/
theorem topTwist_allScalarSaving_iff_curves :
    (∀ d n b,TopTwistScalarSaving n b d) ↔ (∀ n b,TopTwistScalarSaving n b 0) :=
  ⟨fun h ↦ h 0,topTwist_scalarSaving_of_curves⟩

/-- For the original `Claim.topDegreeTwists` statement a uniform square-root estimate on
constructible curves suffices. The curve hypothesis involves no output map,
Fourier exceptional set, or higher-dimensional cohomological comparison. -/
theorem topDegreeTwists_of_curveSums (curves : ∀ n b,TopTwistScalarSaving n b 0) : Claim.topDegreeTwists := by
  intro b
  let I := Fin (b+1) × Fin (b+1)
  choose c q pos estimate using fun i : I ↦ topTwist_scalarSaving_of_curves curves i.2 i.1 b
  let C := ∑ i,c i
  let p₀ := Finset.univ.sup q
  obtain ⟨D,complex⟩ := topTwist_levelComplexity b
  obtain ⟨A,ap,all⟩ := topTwist_trivialBound b
  refine ⟨D,p₀,max A C,ap.trans_le (le_max_left ..),?_⟩
  intro k _ _ large p n m T ψ nt unit size finite e ep
  refine ⟨T.levelExceptions e,complex k p n m T size e,fun z dim ↦ T.levelExceptions_codimension size finite z dim ep,?_⟩
  intro z w ι z' dim total
  have qp : 0<residueSize k := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨(all k p n m T ψ size unit z w e dim).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg qp.le _)),?_⟩
  intro outside
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e≠0)
  let w' := extendVec ι.toRingHom w
  let S := T.domain z'
  let P := groundPhase T z w
  have cx := T.baseFibre_complexity size z'
  have bound := (affineDim_mono (Set.subset_univ S)).trans_eq (affineDim_univ n)
  rw [show affineDim S=↑(d+1) from dim] at bound
  have dn : d+1≤n := by exact_mod_cast bound
  let i : I := (⟨n,by have := cx.1;omega⟩,⟨d,by have := cx.1;omega⟩)
  have high := (Finset.le_sup (f:=q) (Finset.mem_univ i)).trans_lt large
  have cc : c i≤C := Finset.single_le_sum (fun j _ ↦ (pos j).le) (Finset.mem_univ _)
  have stable : topTwistGroundMask S := by
    intro σ x
    let u := Fin.append z' w'
    have fixed : extendVec σ.toRingHom u=u := by
      funext j
      cases j using Fin.addCases with
      | left j => exact (show σ (Fin.append z' w' (j.castAdd m))=Fin.append z' w' (j.castAdd m) by rw [Fin.append_left];exact σ.commutes _)
      | right j => exact (show σ (Fin.append z' w' (j.natAdd p))=Fin.append z' w' (j.natAdd p) by rw [Fin.append_right];exact σ.commutes _)
    have h := (size.2.2.2.2 σ u x).1
    rw [fixed] at h
    have hz : front u=z' := funext (Fin.append_left z' w')
    simpa only [Twists.family,hz] using h
  have geo (x : Vec (Alg k) n) : eval x (geometric P)=
      eval (Fin.append z' x) (geometric T.phase)+dot w' (T.D z' x) := groundPhase_eval T z w ι.toRingHom x
  have free (a : Alg k) : affineDim {x | x∈S ∧ eval x (geometric P)=a}≠(d+1:ℕ) := by
    intro h
    apply outside
    change ∃ y,affineDim {x | x∈T.family.domain (Fin.append z' w') ∧ T.family.value (Fin.append z' w') x=y}=_
    refine ⟨a,?_⟩
    have hz : front (Fin.append z' w')=z' := funext (Fin.append_left z' w')
    have hw : back (Fin.append z' w')=w' := funext (Fin.append_right z' w')
    simpa only [Twists.family,hz,hw,geo,S] using h
  have saved := estimate i k high S P cx stable (groundPhase_degree T size z w) dim free ψ nt
  have read (x : Vec k n) : eval x P=eval (Fin.append z x) T.phase +
      dot w (fun i ↦ eval (Fin.append z x) (T.outputs i)) := by simpa [P] using groundPhase_eval T z w (RingHom.id k) x
  change ‖extensionSum T.family (Algebra.ofId k (Alg k)) ψ (Fin.append z w)‖≤_
  rw [polynomialTwists_trace T unit]
  simp_rw [←read]
  have scale : residueSize k^d*Real.sqrt (residueSize k) = residueSize k^(((d+1:ℕ):ℝ)-1/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast (residueSize k) d,← Real.rpow_add qp]
    congr 1
    push_cast
    ring
  change ‖topTwistMaskedSum S P ψ‖≤_
  change ‖topTwistMaskedSum S P ψ‖≤c i*(residueSize k^d*Real.sqrt (residueSize k)) at saved
  rw [scale] at saved
  exact saved.trans (mul_le_mul_of_nonneg_right (cc.trans (le_max_right ..)) (Real.rpow_nonneg qp.le _))

end DimensionGrowth
