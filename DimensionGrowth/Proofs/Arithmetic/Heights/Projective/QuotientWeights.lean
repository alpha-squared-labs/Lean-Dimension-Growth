/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameMonomials
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicMonomialWeights
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import Mathlib.Algebra.MvPolynomial.Funext

/-! Monomial, Plücker and integral-box estimates on one vertex quotient. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

/-- A map whose kernel is the space of directions annihilating F
recovers F by restricting it to any section of that map. -/
theorem cubicQuotient_on_kernel {k : Type} [Field k] [CharZero k] {n s : ℕ}
    (F : Poly k n) (P : Vec k n →ₗ[k] Vec k s) (onto : Function.Surjective P)
    (ker : (LinearMap.ker P : Set (Vec k n)) = vertex F) :
    ∃ G : Poly k s, F = linearPullback P G ∧ (F.IsHomogeneous 3 → G.IsHomogeneous 3) := by
  obtain ⟨J, sectionEq⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  refine ⟨linearPullback J F,?_,fun hom ↦ homogeneous_linearPullback J hom⟩
  apply MvPolynomial.funext
  intro x
  let v := x - J (P x)
  have zero : v ∈ vertex F := by
    rw [← ker]
    exact LinearMap.mem_ker.mpr (by rw [show v = x - J (P x) from rfl, map_sub,
      show P (J (P x)) = P x from DFunLike.congr_fun sectionEq _, sub_self])
  have shift := eval_add_vertex F zero (J (P x)) 1
  rw [one_smul, show J (P x)+v = x by dsimp only [v]; abel] at shift
  simpa only [eval_linearPullback] using shift

/-- Over each fixed number field the weight bound for every occurring
cubic monomial, the original kernel height, and the image widths hold
for the same integral rows. The constant precedes the cubic equation. -/
theorem quotientMonomials : Claim.quotientMonomials := by
  classical
  intro K _ _ n s
  obtain ⟨C,hC,frames⟩ := cubicMinimumFrame_monomialProducts K n s
  obtain ⟨D,_,kernelHeight⟩ := commonKernel_height_le_widths K n
  let cost := (n:ℝ)^finrank ℚ K
  let A := max 2 (max C (max D cost))
  have hA : 1 < A := lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_max_left ..)
  have cA : C ≤ A := (le_max_left ..).trans (le_max_right 2 _)
  have dA : D ≤ A := (le_max_left D cost).trans ((le_max_right C _).trans (le_max_right 2 _))
  have costA : cost ≤ A := (le_max_right D cost).trans ((le_max_right C _).trans (le_max_right 2 _))
  refine ⟨A,hA,?_⟩
  intro F geo rank
  let V := LinearMap.ker (Fintype.linearCombination K fun i ↦ pderiv i F)
  let N := coordinateAnnihilator V
  have rankN : finrank K N = s := by
    have h : effective F + finrank K V = n := (vertex_kernel_rank F).2
    have h' : finrank K V + finrank K N = n := coordinateAnnihilator_rank V
    omega
  obtain ⟨b,L,unit,box,products⟩ := frames N rankN
  let M := Matrix.of fun i ↦ (b i : Vec K n)
  let P := M.mulVecLin
  have independent : LinearIndependent K M.row := b.linearIndependent.map' N.subtype N.ker_subtype
  have kernel : LinearMap.ker P = V := by
    rw [show LinearMap.ker P = coordinateAnnihilator (Submodule.span K (Set.range M.row)) from
      (coordinateAnnihilator_frame M).symm, show Submodule.span K (Set.range M.row) = N from subspaceBasis_span b]
    exact coordinateAnnihilator_involutive V
  obtain ⟨G, equation, hom⟩ := cubicQuotient_on_kernel F P independent.mulVec_surjective (by
    rw [kernel]; exact (vertex_kernel_rank F).1.symm)
  have homogeneous := hom geo.1
  have rankG : effective G = s := (effective_le_variables G).antisymm
    (rank.symm.le.trans ((congrArg effective equation).le.trans (effective_pullback_le_effective P G)))
  let H := A * coeffHeight F
  have hf : 1 ≤ coeffHeight F := Height.one_le_mulHeight _
  have hH : 1 < H := hA.trans_le (le_mul_of_one_le_right (zero_le_one.trans hA.le) hf)
  have triple (i j l) (h : G.coeff (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single l 1) ≠ 0) :
      L i*L j*L l ≤ H := by
    have bound := products G homogeneous i j l h
    change L i*L j*L l ≤ C * coeffHeight (linearPullback P G) at bound
    rw [← equation] at bound
    exact bound.trans (mul_le_mul_of_nonneg_right cA (zero_le_one.trans hf))
  obtain ⟨w,weights,width⟩ := normalWeights_of_cubicProducts G homogeneous rankG L unit hH triple
  refine ⟨G,w,P,independent.mulVec_surjective,fun x ↦ (congrArg (eval x) equation).trans
    (eval_linearPullback P x G),weights,?_,?_⟩
  · have bound := kernelHeight s M.row L independent box
    have power : H^(∑ i, w i) = ∏ i, L i := by rw [Real.rpow_sum_of_pos (zero_lt_one.trans hH)]; simp only [width]
    change planeHeight (LinearMap.ker P) ≤ A*H^(∑ i,w i)
    rw [power]
    exact bound.trans (mul_le_mul_of_nonneg_right dA (Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (unit i)))
  · rintro B hB _ ⟨x,hx,rfl⟩ i
    have bound := integralDot_width (zero_le_one.trans (unit i)) (zero_le_one.trans hB) (box i) hx
    refine ⟨bound.1, fun v ↦ (bound.2 v).trans ?_⟩
    change cost * L i * B ≤ A * B * H^(w i)
    rw [width, mul_right_comm A]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right costA (zero_le_one.trans (unit i))) (zero_le_one.trans hB)

end DimensionGrowth
