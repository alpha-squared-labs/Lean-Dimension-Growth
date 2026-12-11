/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilPlanes
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceSectionCriteria
import Mathlib.Algebra.MvPolynomial.Funext

/-! Extending three fixed columns to a nonconical cubic surface in the cubic threefold count.
If every extension is a cone, the restricted first polars recover its
normalized vertex by one linear map. Translation along those vertices
forces the entire original equation to factor through three variables. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def extendTernaryFrame (T : Vec k 3 →ₗ[k] Vec k n) (w : Vec k n) : Vec k 4 →ₗ[k] Vec k n :=
  (LinearMap.proj (R := k) (φ := fun _ : Fin 4 ↦ k) 0).smulRight w +
    T.comp (LinearMap.pi fun i : Fin 3 ↦ LinearMap.proj i.succ)

theorem extendTernaryFrame_apply (T : Vec k 3 →ₗ[k] Vec k n) (w : Vec k n) (z : Vec k 4) :
    extendTernaryFrame T w z = z 0 • w + T (Fin.tail z) := rfl

theorem extendTernaryFrame_infinity (T : Vec k 3 →ₗ[k] Vec k n) (w : Vec k n) (v : Vec k 3) :
    extendTernaryFrame T w (cubicInfinity k v) = T v := by
  simp [extendTernaryFrame_apply,cubicInfinity,Fin.tail_cons]

theorem extendTernaryFrame_injective {T : Vec k 3 →ₗ[k] Vec k n} (inj : Function.Injective T)
    {w : Vec k n} (out : w ∉ LinearMap.range T) : Function.Injective (extendTernaryFrame T w) := by
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro z hz
  rw [extendTernaryFrame_apply] at hz
  have coord : z 0 = 0 := by
    by_contra nonzero
    apply out ((LinearMap.range T).smul_mem_iff nonzero |>.mp ?_)
    rw [eq_neg_of_add_eq_zero_left hz]
    exact (LinearMap.range T).neg_mem (LinearMap.mem_range_self T _)
  have tail : Fin.tail z = 0 := inj (by simpa only [coord,zero_smul,zero_add,map_zero] using hz)
  funext i
  cases i using Fin.cases with
  | zero => exact coord
  | succ j => exact congrFun tail j

theorem extendTernaryFrame_boundary [Infinite k] (T : Vec k 3 →ₗ[k] Vec k n) (w : Vec k n) (F : Poly k n) :
    linearPullback (cubicInfinity k) (linearPullback (extendTernaryFrame T w) F) = linearPullback T F := by
  apply MvPolynomial.funext
  intro x
  simp [eval_linearPullback,extendTernaryFrame_apply,cubicInfinity,Fin.tail_cons]

/-- A smooth ternary cubic has an injective polar map. -/
theorem smoothTernary_polar_injective [CharZero k] {G : Poly k 3} (hom : G.IsHomogeneous 3)
    (smooth : ∀ x ∈ singularCone G, x = 0) :
    Function.Injective (Fintype.linearCombination k (fun i ↦ pderiv i G)) := by
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro x hx
  exact smooth x ((pointOrder_two_iff_singular G x).mp
    (Ideal.pow_le_pow_right (by decide : 2 ≤ 3) ((cubicTriplePoint_iff_vertex hom x).mpr hx)))

/-- For a cubic with at least four effective variables, any ternary
section with injective first-polar map extends to a full-rank section.
The extension can be made over the same characteristic-zero field. -/
theorem exists_fullRank_cubicExtension [CharZero k] (F : Poly k n) (rank : 4 ≤ effective F)
    (T : Vec k 3 →ₗ[k] Vec k n)
    (inj : Function.Injective (Fintype.linearCombination k (fun i ↦ pderiv i (linearPullback T F)))) :
    ∃ w : Vec k n, effective (linearPullback (extendTernaryFrame T w) F) = 4 := by
  let G := linearPullback T F
  let E := Fintype.linearCombination k (fun i ↦ pderiv i G)
  let S := (linearPullback T).toLinearMap.comp (Fintype.linearCombination k (fun i ↦ pderiv i F))
  obtain ⟨r,inv⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let Q := r.comp S
  have onT (z : Vec k 3) : S (T z) = E z := (polar_linearPullback T F z).symm
  by_contra! conical
  have factor : F = linearPullback Q G := by
    apply MvPolynomial.funext
    intro w
    let J := extendTernaryFrame T w
    let H := linearPullback J F
    let W := LinearMap.ker (Fintype.linearCombination k (fun i ↦ pderiv i H))
    have dims : effective H + finrank k W = 4 := (vertex_kernel_rank H).2
    have small : effective H ≠ 4 := conical w
    obtain ⟨v,nv⟩ := (finrank_pos_iff_exists_ne_zero (R := k) (M := W)).mp (by omega)
    have coords (z : Vec k 4) (hz : z ∈ W) : z 0 • Q w + Fin.tail z = 0 := by
      have pol : polar (linearPullback J F) z = 0 := hz
      rw [polar_linearPullback] at pol
      have pull := congrArg (linearPullback (cubicInfinity k)) pol
      rw [extendTernaryFrame_boundary,map_zero] at pull
      change S (J z) = 0 at pull
      rw [show J z = _ from extendTernaryFrame_apply T w z,map_add,map_smul,onT] at pull
      have back (y : Vec k 3) : r (E y) = y := DFunLike.congr_fun inv y
      simpa only [Q,LinearMap.comp_apply,map_add,map_smul,back,map_zero] using congrArg r pull
    have lead : v.val 0 ≠ 0 := by
      intro eq
      have tail := coords v.val v.property
      rw [eq,zero_smul,zero_add] at tail
      apply nv
      apply Subtype.ext
      funext i
      cases i using Fin.cases with
      | zero => exact eq
      | succ j => exact congrFun tail j
    let a := (v.val 0)⁻¹ • v.val
    have ha : a ∈ W := W.smul_mem _ v.property
    have a0 : a 0 = 1 := inv_mul_cancel₀ lead
    let y := cubicInfinity k (Q w)
    have sum : y + (1:k) • a = Fin.cons 1 (0 : Vec k 3) := by
      rw [one_smul]
      have h := coords a ha
      rw [a0,one_smul] at h
      funext i
      cases i using Fin.cases with
      | zero => simpa [y,cubicInfinity] using a0
      | succ j => exact congrFun h j
    have shift := eval_add_vertex H ha y 1
    rw [sum] at shift
    change eval (Fin.cons 1 (0 : Vec k 3)) (linearPullback J F) = eval y (linearPullback J F) at shift
    simpa [eval_linearPullback,J,extendTernaryFrame_apply,y,cubicInfinity,G,Fin.tail_cons] using shift
  have collapse : effective F ≤ 3 := factor ▸ effective_pullback_le Q G
  omega

theorem fullRank_cubicFrame_injective {m : ℕ} (J : Vec k m →ₗ[k] Vec k n) (F : Poly k n)
    (full : effective (linearPullback J F) = m) : Function.Injective J := by
  let G := linearPullback J F
  let V := LinearMap.ker (Fintype.linearCombination k (fun i ↦ pderiv i G))
  have dims : effective G + finrank k V = m := (vertex_kernel_rank G).2
  have bot : V = ⊥ := Submodule.finrank_eq_zero.mp (by change effective G = m at full; omega)
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro z hz
  have member : z ∈ V := by
    change polar (linearPullback J F) z = 0
    rw [polar_linearPullback,hz]
    simp [polar]
  exact (bot ▸ member : z ∈ (⊥ : Submodule k (Vec k m)))

end DimensionGrowth
