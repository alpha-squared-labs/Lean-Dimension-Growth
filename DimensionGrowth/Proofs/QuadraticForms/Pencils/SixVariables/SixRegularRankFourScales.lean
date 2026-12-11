/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularSingularFixed
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayExceptionalBound

/-! Sum the original nonzero scale parameters on a rank-four singular ray
where both scalar parameters are free. The two exceptional tests refer to
the original frequency, before translating by the gradient of the cubic. -/

@[expose] public noncomputable section
open Matrix Finset MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixRegular
variable {k : Type} [Field k] [Fintype k]

/-- At rank four the free ray costs q^5 altogether. Outside the linear
and quadratic frequency tests it costs at most q^4 (20 + 3 sqrt q).
The q⁻² here is the normalization of the original two-scalar transform. -/
theorem rankFour_freeRay_sum (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (F : Poly k 8) (P : Pencil k 6)
    (reg : P.regular) (model : ∀ x u,eval (Fin.append x u) F=quad (P.matrix u) x+dot (fun i ↦ eval u (P.b i)) x+eval u P.C)
    (q : Vec k 2) (h w : Vec k 8) (apart : q 0*h 7-q 1*h 6≠0) (rank : (P.matrix q).rank=4) (b y d : Vec k 6)
    (bq : (P.matrix q) *ᵥ b=fun i ↦ eval q (P.b i)) (vy : (P.matrix q) *ᵥ y=front (n:=2) w)
    (gd : (P.matrix q) *ᵥ d=front (n:=2) (gradientAt F h)) :
    let Q := residueSize k
    let S := (Fintype.card k:ℂ)⁻¹^2 * ∑ u : k, if u=0 then 0 else fixedRaySum ψ F P q h w u
    ‖S‖≤Q^5 ∧ ((dot (back (m:=6) (n:=2) w) q-dot b (front (n:=2) w)/2≠0 ∨ quad (P.matrix q) y≠0) →
      ‖S‖≤Q^4*(20+3*Real.sqrt Q)) := by
  intro Q S
  have pos : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have exponent : (6:ℝ)-((P.matrix q).rank:ℝ)/2=4 := by rw [rank]; norm_num
  have power : residueSize k^((6:ℝ)-((P.matrix q).rank:ℝ)/2)=Q^4 := by rw [exponent]; norm_num [Q]
  constructor
  · let T (u : k) : ℂ := if u=0 then 0 else fixedRaySum ψ F P q h w u
    have each (u : k) : ‖T u‖≤Q*(Q*Q^4) := by
      by_cases zero : u=0
      · simp only [T,zero,ite_true,norm_zero]; positivity
      · have bound := (Pencil.fixedRay_countBound ψ nt odd F P model q h w zero).1
        change ‖fixedRaySum ψ F P q h w u‖≤Q*(Q*residueSize k^((6:ℝ)-(P.matrix q).rank/2)) at bound
        rw [power] at bound
        simpa only [T,zero,ite_false] using bound
    change ‖(Fintype.card k:ℂ)⁻¹^2*∑ u,T u‖≤_
    rw [norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le ..) (sq_nonneg _)).trans
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s:=Finset.univ) fun u _ ↦ each u) (sq_nonneg _)).trans_eq
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change Q⁻¹^2*(Q*(Q*(Q*Q^4)))=Q^5
    field_simp
  · intro outside
    have bound := Pencil.freeRay_exceptionalBound ψ nt odd F P reg model q h w apart b y d bq vy gd outside
    change ‖S‖≤residueSize k^((6:ℝ)-(P.matrix q).rank/2)*((20:ℕ)+3*Real.sqrt Q) at bound
    simpa only [power,Nat.cast_ofNat] using bound

end DimensionGrowth.SixRegular
