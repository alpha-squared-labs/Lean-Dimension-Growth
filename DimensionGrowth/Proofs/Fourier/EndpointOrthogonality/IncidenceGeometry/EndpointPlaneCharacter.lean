/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSingleEndpoint
import TauCeti.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! Changing the nontrivial additive character on the original residue
field preserves the centered transform of a homogeneous cubic masked by
the complement of a union of linear spaces. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem conical_singleFT {k : Type} [Field k] [Fintype k] {n : ℕ}
    (g : Vec k n → ℂ) (conical : ∀ a : k, a≠0 → ∀ x, g (a • x)=g x)
    (ψ χ : AddChar k ℂ) (hp : ψ≠1) (hc : χ≠1) (l : Vec k n) :
    singleFT χ g l=singleFT ψ g l := by
  classical
  have primitive := AddChar.IsPrimitive.of_ne_one hp
  let a := primitive.mulShiftAddEquiv.symm χ
  have shift : ψ.mulShift a=χ := primitive.mulShift_mulShiftAddEquiv_symm χ
  have nz : a≠0 := fun eq ↦ hc (by simpa [eq] using shift.symm)
  let e : Vec k n ≃ₗ[k] Vec k n := LinearEquiv.smulOfUnit (Units.mk0 a nz)
  unfold singleFT
  conv_rhs => rw [←e.toEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  rw [show e.toEquiv x=a • x from rfl, conical a nz, ←shift]
  rw [AddChar.mulShift_apply]
  change g x * ψ (a*(l ⬝ᵥ x))=g x * ψ (l ⬝ᵥ (a • x))
  rw [dotProduct_smul, smul_eq_mul]

/-- The frequency support chosen for one nontrivial character works for
every character on the same conical endpoint open. -/
theorem planeComplement_singleFT {k : Type} [Field k] [Fintype k] {n : ℕ}
    (F : Poly k n) (hom : F.IsHomogeneous 3) (O : Set (Vec (Alg k) n))
    (planes : Finset (Submodule (Alg k) (Vec (Alg k) n))) (union : ∀ x,x∈Oᶜ ↔ ∃ W∈planes,x∈W)
    (ψ χ : AddChar k ℂ) (nt : ψ≠1) (nc : χ≠1) (l : Vec k n) :
    let g := centered F {x | geomGrid O x}
    singleFT χ g l=singleFT ψ g l := by
  classical
  intro g
  let φ := algebraMap k (Alg k)
  have invariant (a : k) (na : a≠0) (x : Vec k n) : g (a • x)=g x := by
    let v := extendVec φ x
    have ext : extendVec φ (a • x)=φ a • v := funext fun i ↦ φ.map_mul a (x i)
    have van : eval (a • x) F=0 ↔ eval x F=0 := by simp [hom.eval_smul,na]
    have closed : φ a • v ∈ Oᶜ ↔ v∈Oᶜ := by
      rw [union,union]
      simp only [Submodule.smul_mem_iff _ ((map_ne_zero φ).mpr na)]
    have kept : geomGrid O (a • x) ↔ geomGrid O x := by
      change extendVec φ (a • x)∈O ↔ v∈O
      rw [ext]
      exact not_iff_not.mp closed
    by_cases on : geomGrid O x <;> by_cases zero : eval x F=0 <;> simp [g,centered,kept,van,on,zero]
  exact conical_singleFT g invariant ψ χ nt nc l

end DimensionGrowth
