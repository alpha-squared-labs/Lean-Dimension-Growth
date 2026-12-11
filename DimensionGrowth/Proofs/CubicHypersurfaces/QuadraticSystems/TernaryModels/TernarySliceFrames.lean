/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedTernary
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicSlices
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Completing a smooth ternary section in the proof of the coarse coefficient-height cutoff.
The complementary coordinates are chosen once for each frame. Every
parallel affine slice then has exactly the same cubic at infinity. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n s : ℕ}

/-- The kernel of the frame map would give a singular point of the
restricted cubic. Smoothness also excludes the identically zero form. -/
theorem smoothCubicRestriction_frame {F : Poly k n} (hom : F.IsHomogeneous 3)
    (A : Fin 3 → Vec k n) (smooth : smoothTop (restricted F A)) :
    restricted F A ≠ 0 ∧ Function.Injective (ternaryFrameMap A) := by
  let L := ternaryFrameMap A
  let G := restricted F A
  have hG : G.IsHomogeneous 3 := by
    rw [show G = linearPullback L F from restricted_eq_linearPullback ..]
    exact homogeneous_linearPullback L hom
  have nz : G ≠ 0 := by
    intro eq
    let u : Vec (Alg k) 3 := Pi.single 0 1
    have bad : u ∈ singularCone (atInfinity G) := by simp [eq, atInfinity, geometric, singularCone]
    have zero : u = 0 := smooth bad
    exact (one_ne_zero : (1 : Alg k) ≠ 0) (by simpa [u] using congrFun zero 0)
  have top : atInfinity G = geometric G := by
    rw [atInfinity, hG.totalDegree nz, homogeneousComponent_eq_self hG]
  have origin {P : Poly k n} {d : ℕ} (hp : P.IsHomogeneous (d+1)) : eval 0 P = 0 := by
    rw [eval_zero]
    exact hp.coeff_eq_zero (d := 0) (by simp)
  refine ⟨nz, LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)⟩
  intro x hx
  have sing : x ∈ singularCone G := by
    rw [show G = linearPullback L F from restricted_eq_linearPullback .., singular_linearPullback_iff, hx]
    have zero (i : Fin n) : eval 0 (pderiv i F) = 0 := origin (d := 1) hom.pderiv
    exact ⟨origin hom, fun v _ ↦ by simp only [dot, gradientAt, zero, mul_zero, Finset.sum_const_zero]⟩
  let ι := algebraMap k (Alg k)
  have bad : (ι ∘ x) ∈ singularCone (atInfinity G) := by
    rw [top]
    change eval (ι ∘ x) (MvPolynomial.map ι G) = 0 ∧ _
    refine ⟨by rw [← MvPolynomial.map_eval, sing.1, map_zero], fun i ↦ ?_⟩
    change eval (ι ∘ x) (pderiv i (MvPolynomial.map ι G)) = 0
    rw [pderiv_map, ← MvPolynomial.map_eval, sing.2 i, map_zero]
  have zero : ι ∘ x = 0 := smooth bad
  exact funext fun i ↦ ι.injective ((congrFun zero i).trans (map_zero ι).symm)

/-- A fixed completion of the three columns suffices over the ground
field. The height distortion of its inverse will be paid before slicing. -/
theorem completeTernaryFrame (A : Fin 3 → Vec k (3+s)) (inj : Function.Injective (ternaryFrameMap A)) :
    ∃ e : Vec k (3+s) ≃ₗ[k] Vec k (3+s), ∀ x : Vec k 3,
      e (Fin.append x (0 : Vec k s)) = ternaryFrameMap A x := by
  let J : Vec k 3 →ₗ[k] Vec k (3+s) := {
    toFun := fun x ↦ Fin.append x 0
    map_add' := fun x y ↦ by ext i; cases i using Fin.addCases <;> simp
    map_smul' := fun a x ↦ by ext i; cases i using Fin.addCases <;> simp }
  have hJ : Function.Injective J := fun x y eq ↦ funext fun i ↦ by
    simpa [J] using congrFun eq (i.castAdd s)
  let j := LinearEquiv.ofInjective J hJ
  let l := LinearEquiv.ofInjective (ternaryFrameMap A) inj
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_restrict_eq (j.symm.trans l)
  exact ⟨e, fun x ↦ by simpa [j,l,J] using (he (j x)).symm⟩

/-- The slice identity is a polynomial identity over the original field.
In particular its coefficient height is independent of the frozen tuple. -/
theorem completedTernarySlice_top [Infinite k] (F : Poly k (3+s)) (hom : F.IsHomogeneous 3)
    (A : Fin 3 → Vec k (3+s)) (e : Vec k (3+s) ≃ₗ[k] Vec k (3+s))
    (completion : ∀ x : Vec k 3, e (Fin.append x (0 : Vec k s)) = ternaryFrameMap A x)
    (z : Vec k s) :
    homogeneousComponent 3 (freezeTrailing z (linearPullback e.toLinearMap F)) = restricted F A := by
  rw [(cubicSlice_leading _ (homogeneous_linearPullback e.toLinearMap hom) z).2]
  apply MvPolynomial.funext
  intro x
  rw [eval_freezeTrailing, eval_linearPullback, restricted_eq_linearPullback, eval_linearPullback]
  exact congrArg (fun v ↦ eval v F) (completion x)

end DimensionGrowth
