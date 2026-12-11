/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveContactJacobianOpen
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian

/-! First and second derivatives in the double-contact incidence equations.
At the distinguished section the value equations have the interpolation
matrix as their coefficient block. The derivative equations contribute
twice the unit multiplying each double zero. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth.CurveInterpolation

variable {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι]
variable (u : ι → (MvPolynomial (Option ι ⊕ ι) k)) (s : (Option ι) → (Option ι) → (MvPolynomial (Option ι ⊕ ι) k))

/-- Values of the moving section at the marked points. -/
def markedValue (i : (Option ι)) : (MvPolynomial (Option ι ⊕ ι) k) :=
  i.elim (0 : (MvPolynomial (Option ι ⊕ ι) k)) (fun a : ι ↦ (X (Sum.inr a) : (MvPolynomial (Option ι ⊕ ι) k)) ^ 2 * u a) + ∑ l : (Option ι), (X (Sum.inl l) : (MvPolynomial (Option ι ⊕ ι) k)) * s i l

/-- In centred coordinates the distinguished extra marked point has value
zero, and at every doubled point the initial section is exactly `X² * u`.
The polynomial system consists of all values and the derivatives at the
doubled points, with coefficients of the other sections free to move. -/
def contactJetSystem : (Option ι ⊕ ι) → (MvPolynomial (Option ι ⊕ ι) k) :=
  Sum.elim (markedValue u s) (fun a ↦ pderiv (Sum.inr a) (markedValue u s (.some a)))

private lemma markedDerivative (a : ι) :
    (contactJetSystem u s) (Sum.inr a) =
      2 * (X (Sum.inr a) : (MvPolynomial (Option ι ⊕ ι) k)) * u a + (X (Sum.inr a) : (MvPolynomial (Option ι ⊕ ι) k)) ^ 2 * pderiv (Sum.inr a) (u a) +
        ∑ l : (Option ι), (X (Sum.inl l) : (MvPolynomial (Option ι ⊕ ι) k)) * pderiv (Sum.inr a) (s (.some a) l) := by
  simp [contactJetSystem, markedValue]
  ring

/-- The centred tuple is a common zero of all value and derivative equations. -/
theorem contactJetSystem_zero (i : (Option ι ⊕ ι)) : eval 0 (contactJetSystem u s i) = 0 := by
  cases i with
  | inl i => cases i <;> simp [contactJetSystem,markedValue]
  | inr a => simp [markedDerivative]

/-- At the marked section the Jacobian factors as the evaluation determinant
times the product of the second derivatives. The derivative rows may have
arbitrary entries in the section-coefficient columns. -/
theorem contactJetSystem_det :
    eval 0 (contactJacobian (contactJetSystem u s)) =
      (Matrix.of fun l i : (Option ι) ↦ eval 0 (s i l)).det * ∏ i, (2 * eval 0 (u i)) := by
  classical
  let M : Matrix (Option ι ⊕ ι) (Option ι ⊕ ι) k := Matrix.of fun l i ↦ eval 0 (pderiv l (contactJetSystem u s i))
  have eq : eval 0 (contactJacobian (contactJetSystem u s)) = M.det := by
    rw [contactJacobian, RingHom.map_det]
    rfl
  rw [eq, ← Matrix.fromBlocks_toBlocks M]
  have a : M.toBlocks₁₁ = Matrix.of fun l i : (Option ι) ↦ eval 0 (s i l) := by
    ext l i
    cases i <;> cases l <;> simp [M,Matrix.toBlocks₁₁,contactJetSystem,markedValue,
      Pi.single_apply, apply_ite]
  have c : M.toBlocks₂₁ = 0 := by
    ext l i
    cases i <;> simp [M,Matrix.toBlocks₂₁,contactJetSystem,markedValue,Pi.single_apply,apply_ite]
  have d : M.toBlocks₂₂ = Matrix.diagonal fun i ↦ 2 * eval 0 (u i) := by
    ext l i
    by_cases e : l = i
    · subst i
      simp [M,Matrix.toBlocks₂₂,markedDerivative,mul_comm, map_ofNat]
    · simp [M,Matrix.toBlocks₂₂,markedDerivative,Pi.single_apply,e,Ne.symm e]
  rw [a,c,d,Matrix.det_fromBlocks_zero₂₁,Matrix.det_diagonal]

/-- At a curve DVR, vanishing of both the function and its derivative at
the point forces order at least two, provided the derivation sends a
uniformizer to a unit. -/
theorem doubleOrder_of_zero_derivative {k R : Type*} [CommRing k] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra k R] (D : Derivation k R R)
    {π g : R} (uniform : Irreducible π) (étale : IsUnit (D π))
    (zero : g ∈ IsLocalRing.maximalIdeal R) (deriv : D g ∈ IsLocalRing.maximalIdeal R) :
    2 ≤ Ring.ord R g := by
  let m := IsLocalRing.maximalIdeal R
  have hπ : π ∈ m := uniform.not_isUnit
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (uniform.maximalIdeal_eq ▸ zero)
  have derivative : π * D b + b * D π ∈ m := by simpa only [D.leibniz,smul_eq_mul] using deriv
  have hb : b ∈ m := ((inferInstance : m.IsPrime).mem_or_mem
    ((m.add_mem_iff_right (m.mul_mem_right _ hπ)).mp derivative)).resolve_right
      (fun h ↦ (show ¬IsUnit (D π) from h) étale)
  have square : π * b ∈ m ^ 2 := by rw [sq]; exact Ideal.mul_mem_mul hπ hb
  have hpow : π ^ 2 ∣ π * b := Ideal.mem_span_singleton.mp (by
    simpa only [m,uniform.maximalIdeal_eq,Ideal.span_singleton_pow] using square)
  have bound := Ring.ord_le_ord_of_dvd hpow
  simpa only [Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero uniform.ne_zero),Ring.ord_of_irreducible uniform,
    two_nsmul,one_add_one_eq_two] using bound

end DimensionGrowth.CurveInterpolation
