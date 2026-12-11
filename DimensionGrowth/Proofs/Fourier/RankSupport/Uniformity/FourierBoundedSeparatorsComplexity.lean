/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.MvPolynomial.Basic

/-! Equations of bounded degree separating every exterior point give a
single chart of uniform complexity by taking a basis of the vanishing subspace. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- At most the dimension of the polynomials of degree at most D many
equations suffice, over the original field. -/
theorem complexity_of_boundedSeparators {k : Type} [Field k] {p : ℕ}
    (C : Set (Vec k p)) (D : ℕ)
    (separate : ∀ x, x ∉ C → ∃ f ∈ vanishingIdeal k C, f.totalDegree ≤ D ∧ eval x f ≠ 0) :
    complexity C (p + max ((D+p).choose p) D + 1) := by
  classical
  let V : Submodule k (Poly k p) := restrictTotalDegree (Fin p) k D
  let W : Submodule k V := ((vanishingIdeal k C).restrictScalars k).comap V.subtype
  have : Module.Free k W := Module.Free.of_divisionRing k W
  have : Module.Finite k V := inferInstanceAs (Module.Finite k (restrictTotalDegree (Fin p) k D))
  let basis := Module.finBasis k W
  let m := Module.finrank k W
  let f (i : Fin m) : Poly k p := (basis i).val.val
  let U : Chart k p := ⟨List.ofFn f,[]⟩
  have size : m ≤ (D+p).choose p := (Submodule.finrank_le W).trans_eq
    (by simpa only [V,Fintype.card_fin] using TauCeti.finrank_restrictTotalDegree (Fin p) k D)
  have bounded : U.bounded (max ((D+p).choose p) D) := by
    constructor
    · simpa [U] using size.trans (le_max_left _ D)
    · intro g hg
      obtain ⟨i,rfl⟩ : ∃ i, f i = g := by simpa [U,List.mem_ofFn] using hg
      exact ((mem_restrictTotalDegree _ _ _).mp (basis i).val.property).trans (le_max_right _ _)
  have same : C = U.carrier := by
    ext x
    constructor
    · intro hx
      refine ⟨?_,by simp [U]⟩
      intro g hg
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
      have vanish : f i ∈ vanishingIdeal k C := (basis i).property
      exact vanish x hx
    · intro hx
      by_contra out
      obtain ⟨g,vanish,degree,nz⟩ := separate x out
      let v : W := ⟨⟨g,(mem_restrictTotalDegree _ _ _).mpr degree⟩,vanish⟩
      let ev : W →ₗ[k] k := (aeval x).toLinearMap.comp (V.subtype.comp W.subtype)
      have zero : ev = 0 := basis.ext fun i ↦ hx.1 (f i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
      exact nz (congrArg (fun l : W →ₗ[k] k ↦ l v) zero)
  exact same ▸ Chart.complexity_carrier bounded

end DimensionGrowth.Fourier
