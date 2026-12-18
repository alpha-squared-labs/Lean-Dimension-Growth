/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
public import DimensionGrowth.Sharp.ConicDichotomy
public import DimensionGrowth.Sharp.BadHyperplanes
public import DimensionGrowth.Sharp.NormalCertificate
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic

/-! Exact endpoint. Adapted from FrameSectionPoints. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpConic


theorem notQuartic {k : Type} [Field k] [IsAlgClosed k] {F Q : Poly k 3}
    (hom : F.IsHomogeneous 4) (irr : Irreducible F) (qh : Q.IsHomogeneous 2)
    (nz : Q ≠ 0) (van : ∀ x, eval x Q = 0 → eval x F = 0) : False := by
  have vanish : F ∈ vanishingIdeal k (zeroLocus k (Ideal.span {Q})) := by
    intro x hx
    have eq := hx Q (Ideal.subset_span (Set.mem_singleton _))
    simpa only [aeval_eq_eval] using van x (by simpa only [aeval_eq_eval] using eq)
  rw [vanishingIdeal_zeroLocus_eq_radical] at vanish
  obtain ⟨m,hm⟩ := vanish
  have nu : ¬IsUnit Q := fun h ↦ by
    have d := (isUnit_iff_totalDegree_of_isReduced.mp h).2
    rw [qh.totalDegree nz] at d
    contradiction
  obtain ⟨p,pr,div⟩ := WfDvdMonoid.exists_irreducible_factor nu nz
  have dp := pr.prime.dvd_of_dvd_pow (div.trans (Ideal.mem_span_singleton.mp hm))
  have bad := totalDegree_le_of_dvd_of_isDomain ((pr.associated_of_dvd irr dp).symm.dvd.trans div) nz
  rw [qh.totalDegree nz,hom.totalDegree irr.ne_zero] at bad
  omega

variable {K : Type} [Field K] [NumberField K]

theorem badPlane {F Q : Poly K 4} {y : Vec K 4} (hom : F.IsHomogeneous 4) (ny : y ≠ 0)
    (qh : Q.IsHomogeneous 2)
    (proper : ∃ z : Vec (Alg K) 4, dot (algebraMap K (Alg K) ∘ y) z = 0 ∧ eval z (geometric Q) ≠ 0)
    (van : ∀ z : Vec (Alg K) 4, dot (algebraMap K (Alg K) ∘ y) z = 0 →
      eval z (geometric Q) = 0 → eval z (geometric F) = 0) :
    SharpPencil.bad F 4 (plane y) := by
  let ι := algebraMap K (Alg K)
  let W := LinearMap.ker (dotProductEquiv (Alg K) (Fin 4) (ι ∘ y))
  have span : baseSpace (plane y) = W := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro z ⟨x,hx,rfl⟩
      change dot (ι ∘ y) (ι ∘ x) = 0
      simpa [dot] using congrArg ι (show dot y x = 0 from hx)
    · rw [baseSpace_finrank,dimension ny]
      have ne : ι ∘ y ≠ 0 := fun eq ↦ ny (funext fun i ↦ ι.injective ((congrFun eq i).trans ι.map_zero.symm))
      have dim := Module.Dual.finrank_ker_add_one_of_ne_zero
        (show dotProductEquiv (Alg K) _ (ι ∘ y) ≠ 0 from (dotProductEquiv _ _).map_ne_zero_iff.mpr ne)
      rw [finrank_fin_fun] at dim
      change finrank (Alg K) W + 1 = 4 at dim
      exact Nat.add_right_cancel (show 3+1 = finrank (Alg K) W + 1 from dim.symm)
  let b := Module.finBasisOfFinrankEq K (plane y) (dimension ny)
  let L := frameEmbedding b
  let J := (L.toMatrix'.map ι).mulVecLin
  have image : L.range = plane y := by
    simp [L,frameEmbedding,LinearMap.range_comp]
  have ran : J.range = W := (frameEmbedding_baseChange b).2.trans span
  refine ⟨3,L,image,?_⟩
  intro geo
  have pull : geometric (linearPullback L F) = linearPullback J (geometric F) := linearPullback_baseChange ..
  have irr := geo.2
  rw [pull] at irr
  apply notQuartic (homogeneous_linearPullback J (hom.map ι)) irr (homogeneous_linearPullback J (qh.map ι))
  · obtain ⟨z,mem,nz⟩ := proper
    obtain ⟨x,rfl⟩ := ran.ge (show z ∈ W from mem)
    intro zero
    change linearPullback J (geometric Q) = 0 at zero
    exact nz ((eval_linearPullback J x (geometric Q)).symm.trans (by rw [zero,map_zero]))
  · intro x eq
    rw [eval_linearPullback] at eq ⊢
    exact van _ (show J x ∈ W from ran.le (LinearMap.mem_range_self J x)) eq

end DimensionGrowth.SharpConic
