/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryOppositeSlices
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryDifferential
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks

/-! Original opposite-scalar estimates in the open part of the ternary
shift space and exact support in the five coefficient frequencies. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k] [Fintype k] (M : SixPolarBinaryModel k)

private theorem oppositeFiber_card [NeZero (2:k)] (p : Vec k 3) (v : Vec k 5) {b : k} (nb : b≠0) :
    (M.oppositeFiber p v b).card≤(Fintype.card k)^(3-(jacobian M.ternary.outputs p).rank) := by
  classical
  let J := (jacobian M.ternary.outputs p).mulVecLin
  let S := M.oppositeFiber p v b
  by_cases hit : S.Nonempty
  · obtain ⟨a,mem⟩ := hit
    have same {x : Vec k 3} (hx : x∈S) : J x=J a := by
      have eq := (M.oppositeFiber_equation p v hx).trans (M.oppositeFiber_equation p v mem).symm
      exact add_right_cancel (smul_right_injective _ nb eq)
    let T (x : S) : J.ker := ⟨x.val-a,by change J (x.val-a)=0;rw [map_sub,same x.property,sub_self]⟩
    have inj : Function.Injective T := fun x y eq ↦ Subtype.ext (sub_left_inj.mp (congrArg Subtype.val eq))
    have bound := Fintype.card_le_of_injective T inj
    have dim := J.finrank_range_add_finrank_ker
    rw [finrank_fin_fun,Matrix.finrank_range_mulVecLin] at dim
    rw [Fintype.card_coe,Module.card_eq_pow_finrank (K:=k),show finrank k J.ker=3-(jacobian M.ternary.outputs p).rank by omega] at bound
    exact bound
  · rw [show M.oppositeFiber p v b=∅ from Finset.not_nonempty_iff_eq_empty.mp hit,Finset.card_empty]
    omega

/-- The exact support uses the Jacobian image of the actual ternary
displacement and is independent of both open masks. -/
theorem oppositeTransform_eq_zero_of_outside [NeZero (2:k)] (ψ : AddChar k ℂ) (p l : Vec k 3)
    (v d : Vec k 5) (h w : Vec k 2) (off : v∉(jacobian M.ternary.outputs p).mulVecLin.range) :
    M.oppositeTransform ψ p l v d h w=0 := by
  let J := (jacobian M.ternary.outputs p).mulVecLin
  have rad : J p=(2:k) • M.ternary.mapValue p := by
    funext i
    change (jacobian M.ternary.outputs p).row i ⬝ᵥ p=2*M.ternary.mapValue p i
    rw [M.ternary.jacobian_quadric_row,dotProduct_comm]
    exact (quadricHessian_spec (M.ternary.quadratic i)).2.2 p
  have self : M.ternary.mapValue p∈J.range := by
    refine ⟨(2:k)⁻¹ • p,?_⟩
    rw [map_smul,rad,inv_smul_smul₀ (NeZero.ne (2:k))]
  have empty (b) : M.oppositeFiber p v b=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    apply off
    rw [←M.oppositeFiber_equation p v hx]
    exact J.range.smul_mem _ (J.range.add_mem (LinearMap.mem_range_self J x) self)
  simp [oppositeTransform,empty]

/-- The binary quadratic coefficient is nonzero on every opposite
slice precisely when the displacement meets the factor. Each ternary
fibre costs at most the cardinality of the differential kernel. -/
theorem oppositeTransform_factor_bound (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (p l : Vec k 3) (v d : Vec k 5) (h w : Vec k 2) (reg : M.factor p≠0) :
    ‖M.oppositeTransform ψ p l v d h w‖≤(residueSize k)^(5+(3-(jacobian M.ternary.outputs p).rank)) := by
  classical
  letI : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  let q := residueSize k
  let j := 3-(jacobian M.ternary.outputs p).rank
  have q0 : 0≤q := Nat.cast_nonneg _
  have each (b : k) (nb : b≠0) :
      ‖∑ x∈M.oppositeFiber p v b,M.slice ψ d h w p l (oppositePoint x b)‖≤q^j*q := by
    apply (norm_sum_le ..).trans
    have norm (x : Vec k 3) : ‖M.slice ψ d h w p l (oppositePoint x b)‖=q :=
      M.regularSlice_norm ψ nt odd d h w p l _ ((M.oppositeCoefficient p x b) ▸ mul_ne_zero (neg_ne_zero.mpr nb) reg)
    simp_rw [norm]
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by dsimp [q,j,residueSize];exact_mod_cast M.oppositeFiber_card p v nb) q0
  rw [oppositeTransform,norm_mul,norm_pow,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (pow_nonneg q0 3)).trans
  have terms (b : k) : ‖if b=0 then 0 else ∑ x∈M.oppositeFiber p v b,M.slice ψ d h w p l (oppositePoint x b)‖≤q^j*q := by
    split_ifs with z
    · simpa using mul_nonneg (pow_nonneg q0 j) q0
    exact each b z
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun b _ ↦ terms b)) (pow_nonneg q0 3)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_add]
  change q^3*(q*(q^j*q))=q^5*q^j
  ring

theorem oppositeTransform_factor_rows (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (p l : Vec k 3) (v d : Vec k 5) (h w : Vec k 2) (reg : M.factor p≠0) :
    ‖M.oppositeTransform ψ p l v d h w‖≤(residueSize k)^6 ∧ ((jacobian M.ternary.outputs p).rank=3 →
      ‖M.oppositeTransform ψ p l v d h w‖≤(residueSize k)^5) := by
  letI : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  have bound := M.oppositeTransform_factor_bound ψ nt odd p l v d h w reg
  have nz : p≠0 := fun z ↦ reg (z ▸ M.factor.map_zero)
  have low := fiveTernary_jacobianRank_lower M.ternary p nz
  exact ⟨bound.trans (pow_le_pow_right₀ (by dsimp [residueSize];exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α:=k))) (by omega)),
    fun three ↦ by simpa only [three] using bound⟩

end DimensionGrowth.SixPolarBinaryModel
