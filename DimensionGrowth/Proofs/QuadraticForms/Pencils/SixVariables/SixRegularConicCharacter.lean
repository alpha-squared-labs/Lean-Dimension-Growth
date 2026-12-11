/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularMaskedConic
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticGaussScaling
import Mathlib.NumberTheory.GaussSum

/-! The signed determinant is the quadratic character carried by the
ratio conic. The six tangent variables contribute precisely q³. -/
@[expose] public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.SixRegularPencil
variable {k : Type} [Field k] [Fintype k]

private theorem evenGauss {n m : ℕ} (even : n=2*m) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (A : Mat k n) (sym : A.IsSymm) (unit : A.det≠0) :
    (∑ x : Vec k n,ψ (quad A x))=(quadraticChar k ((-1)^m*A.det):ℂ)*(Fintype.card k:ℂ)^m := by
  obtain ⟨w,_,⟨u,nu,det⟩,product⟩ := quadraticGauss_diagonal ψ odd A sym
  let χ := (quadraticChar k).ringHomComp (Int.castRingHom ℂ)
  let g := gaussSum χ ψ
  have prod_ne : ∏ i,w i ≠ 0 := det ▸ mul_ne_zero (pow_ne_zero _ nu) unit
  have nz (i) : w i≠0 := (Finset.prod_ne_zero_iff.mp prod_ne) i (mem_univ i)
  have one : (∑ x : k,ψ (x^2))=g := by simpa [g,gaussSum,χ] using squareGauss_character ψ nt odd 1 one_ne_zero
  have factor (i) : (∑ x : k,ψ (w i*x^2))=χ (w i)*g := by
    change _=(quadraticChar k (w i):ℂ)*g
    simpa only [mul_one,one_mul,one] using squareGauss_scaling ψ nt odd (w i) 1 (nz i) one_ne_zero
  have sq : g^2=χ (-1)*(Fintype.card k:ℂ) := gaussSum_sq
    ((MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α:=ℂ))).mpr (quadraticChar_ne_one odd))
    ((quadraticChar_isQuadratic k).comp _) (AddChar.IsPrimitive.of_ne_one nt)
  have usq : χ u^2=1 := by change (quadraticChar k u:ℂ)^2=1; exact_mod_cast quadraticChar_sq_one nu
  have disc : ∏ i,χ (w i)=χ A.det := by rw [←map_prod χ,det,map_mul,map_pow,usq,one_mul]
  rw [show (∑ x : Vec k n,ψ (quad A x))=∏ i,∑ z : k,ψ (w i*z^2) by simpa using product 1]
  simp_rw [factor]
  rw [prod_mul_distrib,disc,prod_const,card_univ,Fintype.card_fin,show g^n=g^(2*m) by rw [even],pow_mul,sq,mul_pow]
  change _=χ ((-1)^m*A.det)*_
  rw [map_mul,map_pow]; ring

theorem gauss_signedDet (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (P : Pencil k 6)
    (t : Vec k 2) (reg : regularAt P t) :
    gauss ψ P t=(quadraticChar k (-(P.matrix t).det):ℂ)*(Fintype.card k:ℂ)^3 := by
  simpa only [gauss,show (-1:k)^3= -1 by ring,neg_one_mul] using evenGauss (n:=6) (m:=3) (by decide) ψ nt odd (P.matrix t)
    ((P.sym₀.smul _).add (P.sym₁.smul _)) reg

/-- A normalized conic integrand with only the Kummer and additive characters. -/
def characterTerm (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8) (U d ρ s : k) : ℂ :=
  let f := w+U • gradientAt F h
  let κ := 2*U*eval h F+dot w h
  ∑ t : Vec k 2,if regularAt P t then (quadraticChar k (-(P.matrix t).det):ℂ)*
    ψ ((U*eval h F-κ*ρ)+d*s*pencilPhase P (d⁻¹ • front (n:=2) f) (d⁻¹ • back (m:=6) f) t) else 0

theorem conicTerm_eq_character (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8) (U d ρ s : k) :
    conicTerm ψ F P h w U d ρ s=(Fintype.card k:ℂ)^3*characterTerm ψ F P h w U d ρ s := by
  simp only [conicTerm,characterTerm,mul_sum]
  apply sum_congr rfl; intro t _
  split_ifs with reg
  · rw [gauss_signedDet ψ nt odd P t reg,AddChar.map_add_eq_mul]; ring
  · simp

private theorem conicAverage_mul (U d : k) (c : ℂ) (f : k → k → k → ℂ) :
    conicAverage U d (fun a r s ↦ c*f a r s)=c*conicAverage U d f := by
  simp only [conicAverage,mul_div_assoc',mul_sum,mul_add,mul_ite,mul_zero]

/-- Including the original q⁻² normalization leaves the single factor q
multiplying the sum of the Kummer–Artin–Schreier traces on the two conics. -/
theorem maskedRegularPiece_character_error [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 6) (reg : P.regular)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (h w : Vec k 8) (d : k) (hd : ¬IsSquare d) :
    ‖(Fintype.card k:ℂ)*(∑ U ∈ univ.filter (·≠(0:k)),conicAverage U d (characterTerm ψ F P h w U))-
      maskedRegularPiece ψ F P h w‖≤12*residueSize k^4 := by
  have eq (U : k) : conicTerm ψ F P h w U=fun a r s ↦ (Fintype.card k:ℂ)^3*characterTerm ψ F P h w U a r s :=
    funext fun a ↦ funext fun r ↦ funext fun s ↦ conicTerm_eq_character ψ nt odd F P h w U a r s
  have result := maskedRegularPiece_conic_error ψ nt odd hom P reg model h w d hd
  simp only [twoConicSum,eq,conicAverage_mul,←mul_sum,←mul_assoc] at result
  have nz : (Fintype.card k:ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rwa [show (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^3=Fintype.card k by field_simp] at result

end DimensionGrowth.SixRegularPencil
