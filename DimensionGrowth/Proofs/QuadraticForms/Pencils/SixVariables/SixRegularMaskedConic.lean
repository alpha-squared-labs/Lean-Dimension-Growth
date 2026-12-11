/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRatioConic
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreScalarChange

/-! The regular-centre summand of the original masked transform is
approximated by the two rational conic sums, with an absolute error
at the generic row scale, for each displacement and frequency. -/
@[expose] public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.SixRegularPencil
variable {k : Type} [Field k] [Fintype k]

def maskedRegularPiece (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8) : ℂ :=
  scalarPiece ψ F {x | regularAt P (back (m:=6) (n:=2) x)}
    (fun h x a b ↦ a*b*(a+b)≠0 ∧ regularAt P (back (m:=6) (n:=2) (x+(b/(a+b)) • h))) h w

def sumRatios (f : k → k → ℂ) : ℂ :=
  ∑ U ∈ univ.filter (·≠(0:k)),∑ ρ ∈ quadricZeroCentreRatios k,f (U/(ρ*(1-ρ))) ρ

theorem maskedRegularPiece_eq_ratios (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8) :
    maskedRegularPiece ψ F P h w=(Fintype.card k:ℂ)⁻¹^2*sumRatios (regularPair ψ F P h w) := by
  let S := {x : Vec k 8 | regularAt P (back (m:=6) (n:=2) x)}
  let slice (a b : k) := phaseSum ψ {x | appendMask S h x ∧ regularAt P (back (m:=6) (n:=2) (x+(b/(a+b)) • h))}
    (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x)
  have masked (a b : k) : phaseSum ψ {x | appendMask S h x ∧ a*b*(a+b)≠0 ∧
      regularAt P (back (m:=6) (n:=2) (x+(b/(a+b)) • h))} (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x)=
      if a*b*(a+b)≠0 then slice a b else 0 := by by_cases good : a*b*(a+b)≠0 <;> simp [good,slice,phaseSum]
  unfold maskedRegularPiece scalarPiece
  apply congrArg (_*·)
  change (∑ a : k,∑ b : k,phaseSum ψ {x | appendMask S h x ∧ a*b*(a+b)≠0 ∧
    regularAt P (back (m:=6) (n:=2) (x+(b/(a+b)) • h))} (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x))=_
  simp_rw [masked]
  have changeVars := quadricZeroCentre_scalarChangeOn (fun _ : k ↦ True) slice
  simp only [and_true] at changeVars
  rw [changeVars]
  apply sum_congr rfl; intro U hu
  apply sum_congr rfl; intro ρ hr
  have nu := (mem_filter.mp hu).2
  obtain ⟨nr,no⟩ := (mem_filter.mp hr).2
  have den : 1-ρ≠0 := sub_ne_zero.mpr no.symm
  have ratio := (quadricZeroCentre_scalar_inverse U ρ nu nr no).2.2
  have left : (1-ρ)*(U/(ρ*(1-ρ)))=U/ρ := by field_simp
  have right : ρ*(U/(ρ*(1-ρ)))=U/(1-ρ) := by field_simp
  simp only [slice,regularPair,left,right,ratio]
  congr 1
  ext x; change (_ ∧ _) ∧ _ ↔ _ ∧ _ ∧ _
  tauto

private theorem sumRatios_eq_pairs (f : k → k → ℂ) :
    sumRatios f=((univ.filter (·≠(0:k))) ×ˢ quadricZeroCentreRatios k).sum (fun t ↦ f t.1 t.2) := by
  let D := univ.filter (·≠(0:k))
  rw [sumRatios,sum_product,sum_comm,Finset.sum_comm (s:=D)]
  apply sum_congr rfl; intro ρ hr
  obtain ⟨nr,no⟩ := (mem_filter.mp hr).2
  have nz := mul_ne_zero nr (sub_ne_zero.mpr no.symm)
  let e := Equiv.mulRight₀ (ρ*(1-ρ))⁻¹ (inv_ne_zero nz)
  apply sum_bij (fun a _ ↦ e a)
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _,mul_ne_zero (mem_filter.mp ha).2 (inv_ne_zero nz)⟩
  · exact fun _ _ _ _ eq ↦ e.injective eq
  · intro b hb
    refine ⟨b*(ρ*(1-ρ)),mem_filter.mpr ⟨mem_univ _,mul_ne_zero (mem_filter.mp hb).2 nz⟩,?_⟩
    change b*(ρ*(1-ρ))*(ρ*(1-ρ))⁻¹=b
    field_simp
  · intro a _; simp [e,div_eq_mul_inv]

def conicAverage (U d : k) (f : k → k → k → ℂ) : ℂ :=
  (∑ ρ ∈ quadricZeroCentreRatios k,
      ((∑ s : k,if s^2=ρ*(1-ρ)/U then f 1 ρ s else 0)+
       (∑ s : k,if s^2=d*(ρ*(1-ρ)/U) then f d ρ s else 0)))/2

def twoConicSum (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 6) (h w : Vec k 8) (d : k) : ℂ :=
  (Fintype.card k:ℂ)⁻¹^2 * ∑ U ∈ univ.filter (·≠(0:k)),conicAverage U d (conicTerm ψ F P h w U)

theorem maskedRegularPiece_conic_error [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 6) (reg : P.regular)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (h w : Vec k 8) (d : k) (hd : ¬IsSquare d) :
    ‖twoConicSum ψ F P h w d-maskedRegularPiece ψ F P h w‖≤12*residueSize k^4 := by
  have exactSum : twoConicSum ψ F P h w d=(Fintype.card k:ℂ)⁻¹^2*sumRatios (openPair ψ F P h w) := by
    apply congrArg (_*·); apply sum_congr rfl; intro U hu
    apply (div_eq_iff (by norm_num : (2:ℂ)≠0)).mpr
    rw [mul_comm]; exact (openRatio_twoConics ψ nt odd F P h w (mem_filter.mp hu).2 d hd).symm
  rw [exactSum,maskedRegularPiece_eq_ratios,←mul_sub,sumRatios_eq_pairs,sumRatios_eq_pairs,←sum_sub_distrib]
  exact endpoint_error_normalized ψ nt odd hom P reg model h w _
    (fun a ha ↦ (mem_filter.mp (mem_product.mp ha).1).2)

end DimensionGrowth.SixRegularPencil
