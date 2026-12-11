/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareArithmeticFlag
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual

/-! Identify the singular space and its five quadratic polars in the
ground-field frame of the nonzero residual cube. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
  {L : Vec k n →ₗ[k] Vec k 5 × Vec k 3} {κ : k}

omit [CharZero k] in
private theorem squareFrame_line
    (form : ∀ x, eval x F = dot (L x).1 (ternarySquareCentreMap (L x).2) + κ*((L x).2 2)^3)
    {v : Vec k n} (tangent : (L v).2 = 0) (x : Vec k n) (t : k) :
    eval (x+t • v) F = eval x F + t * dot (L v).1 (ternarySquareCentreMap (L x).2) := by
  rw [form, form x, map_add, map_smul]
  change dot ((L x).1+t • (L v).1) (ternarySquareCentreMap ((L x).2+t • (L v).2)) +
    κ*(((L x).2+t • (L v).2) 2)^3 = _
  rw [tangent,smul_zero,add_zero]
  change ((L x).1+t • (L v).1) ⬝ᵥ _ + _ = _
  rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
  dsimp only [dot,dotProduct]
  ring

/-- The polar along an original tangent vector has the five prescribed
quadratic outputs in the three normal coordinates, with their original
linear coefficients. -/
theorem fiveTernary_squareFrame_polar
    (form : ∀ x, eval x F = dot (L x).1 (ternarySquareCentreMap (L x).2) + κ*((L x).2 2)^3)
    {v : Vec k n} (tangent : (L v).2 = 0) (x : Vec k n) :
    eval x (polar F v) = dot (L v).1 (ternarySquareCentreMap (L x).2) := by
  obtain ⟨f,values,slope⟩ := affineLine_polar_evaluation F x v
  let a := dot (L v).1 (ternarySquareCentreMap (L x).2)
  have linear : f = Polynomial.C (eval x F) + Polynomial.X * Polynomial.C a := by
    apply Polynomial.funext
    intro t
    rw [values,squareFrame_line form tangent]
    simp [a]
    exact mul_comm .. 
  simpa [linear,a] using (slope 0).symm

/-- For a nonzero residual cube the three original normal coordinates
cut out the entire singular cone over the field of the frame. -/
theorem fiveTernary_squareFrame_singularCone (hom : F.IsHomogeneous 3)
    (onto : Function.Surjective L) (nz : κ ≠ 0)
    (form : ∀ x, eval x F = dot (L x).1 (ternarySquareCentreMap (L x).2) + κ*((L x).2 2)^3) :
    singularCone F = {x | (L x).2 = 0} := by
  classical
  ext x
  have outputs : (L x).2 = 0 → ternarySquareCentreMap (L x).2 = 0 := by
    intro hx
    rw [hx]
    funext i
    fin_cases i <;> simp [ternarySquareCentreMap]
  constructor
  · rintro ⟨zero,gradient⟩
    have all (i : Fin 5) : ternarySquareCentreMap (L x).2 i = 0 := by
      obtain ⟨v,hv⟩ := onto (Pi.single i 1,0)
      have coeff := fiveTernary_squareFrame_polar form (v:=v) (by rw [hv]) x
      have van : eval x (polar F v) = 0 := by simp [polar,gradient]
      rw [hv] at coeff
      change _ = Pi.single i (1:k) ⬝ᵥ _ at coeff
      simpa only [single_dotProduct,one_mul] using coeff.symm.trans van
    have first : (L x).2 0 = 0 := by simpa [ternarySquareCentreMap] using all 0
    have second : (L x).2 1 = 0 := by simpa [ternarySquareCentreMap] using all 2
    have killed : ternarySquareCentreMap (L x).2 = 0 := funext all
    have third : (L x).2 2 = 0 := by
      simpa [form x,killed,dot,nz] using zero
    change (L x).2 = 0
    funext j
    fin_cases j <;> assumption
  · intro hx
    change (L x).2 = 0 at hx
    have zero : eval x F = 0 := by rw [form,outputs hx,hx]; simp [dot]
    refine ⟨zero,fun i ↦ ?_⟩
    let v : Vec k n := Pi.single i 1
    have line := squareFrame_line form hx v 1
    rw [one_smul,one_mul,← fiveTernary_squareFrame_polar form hx v] at line
    have mixed := cubic_add_polars hom v x
    rw [line,zero,add_zero] at mixed
    have killed := (add_eq_left.mp mixed.symm)
    have p : polar F v = pderiv i F := by simp [v,polar,Pi.single_apply,ite_smul]
    rwa [p] at killed

end DimensionGrowth
