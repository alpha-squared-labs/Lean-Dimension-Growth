/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOriginalScalars

/-! The additive polynomial trace on a bounded or unbounded mask over
an arbitrary finite extension, in the actual extension-field coordinates. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.EndpointOrthogonality
variable {k L : Type} [Field k] [Fintype k] [Field L] [Fintype L] [Algebra k L] [FiniteDimensional k L]

omit [Fintype k] in
/-- Expansion of the original polynomial phase at the chosen embedding
of a finite extension. The geometric mask need not be defined over k. -/
theorem polynomialPhase_extensionSum (j : L →ₐ[k] Alg k) {n : ℕ} (S : Set (Vec (Alg k) n))
    (P : Poly k n) (ψ : AddChar k ℂ) :
    extensionSum (polynomialPhase S P) j ψ 0 =
      ∑ x : Vec L n, if extendVec j.toRingHom x ∈ S then extendChar ψ (eval x (MvPolynomial.map (algebraMap k L) P)) else 0 := by
  have inv (x : L) : geometricValue j (j x)=x := Function.leftInverse_invFun j.injective x
  have one : geometricValue j 1=1 := by simpa only [map_one] using inv 1
  have mapP : MvPolynomial.map j.toRingHom (MvPolynomial.map (algebraMap k L) P) = geometric P := by
    rw [MvPolynomial.map_map]
    exact congrArg (fun h : k →+* Alg k ↦ MvPolynomial.map h P) (RingHom.ext j.commutes)
  unfold extensionSum
  apply Finset.sum_congr rfl
  intro x _
  have value : geometricValue j (eval (extendVec j.toRingHom x) (geometric P)) = eval x (MvPolynomial.map (algebraMap k L) P) := by
    rw [←mapP]
    exact (congrArg (geometricValue j) (MvPolynomial.map_eval j.toRingHom x _).symm).trans (inv _)
  change (if extendVec j.toRingHom x ∈ S then (quadraticChar L (geometricValue j 1) : ℂ)*
    extendChar ψ (geometricValue j (eval (extendVec j.toRingHom x) (geometric P))) else 0) = _
  simp only [one,map_one,Int.cast_one,one_mul,value]

end DimensionGrowth.EndpointOrthogonality
