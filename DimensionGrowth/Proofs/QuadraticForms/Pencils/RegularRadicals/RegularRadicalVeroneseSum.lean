/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalVeronesePlane
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRegularCentre
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreScalarChange

/-! The determinant test for the regular Veronese centres gains a
whole power after the sum over the two original scalars. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
open DimensionGrowth.Pencil
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.RegularRadical

/-- In the critical case m=4, f=3 a nonzero frequency determinant lets
at most q scalar pairs survive. Each has at most four normal centres. -/
theorem VeroneseFrame.off_bound {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    {P : Pencil k 7} (V : VeroneseFrame P) {F : Poly k 9} (hom : F.IsHomogeneous 3)
    (full : effective F=9) (three : finrank k P.commonRadical=3)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (h w : Vec k 9)
    (outside : disc (V.frequency (front (m:=7) (n:=2) w))≠0) :
    ‖regularPart ψ F P h w‖≤4*residueSize k^4 := by
  let Q := residueSize k
  have pos : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  let l := front (m:=7) (n:=2) w
  let D := front (m:=7) (n:=2) (gradientAt F h)
  let S := P.regularRadicalMask
  let slice (a b : k) := phaseSum ψ {x | appendMask S h x ∧ regularDirection P (back (m:=7) (x+(b/(a+b)) • h))}
    (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x)
  let term (a b : k) := if a*b*(a+b)≠0 then slice a b else 0
  have read : regularPart ψ F P h w=(Fintype.card k:ℂ)⁻¹^2 * ∑ a : k,∑ b : k,term a b := by
    unfold regularPart scalarPiece
    congr 1
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    by_cases live : a*b*(a+b)≠0
    · rw [show term a b=slice a b from ite_eq_left live]
      apply congrArg (fun A ↦ phaseSum ψ A _)
      ext x
      exact ⟨fun ⟨s,_,t⟩ ↦ ⟨s,t⟩,fun ⟨s,t⟩ ↦ ⟨s,live,t⟩⟩
    · simp only [term,slice,S,phaseSum,Set.mem_ofPred_eq,live,false_and,and_false,ite_false,sum_const_zero]
  let E := splitEndpointCoordinates k 7 2
  have frame : P.hasModel F := ⟨E.toLinearMap,E.surjective,fun x ↦ by
    have e := model (E x).1 (E x).2
    change eval (E.symm (E x)) F=_ at e
    rwa [E.symm_apply_apply] at e⟩
  have ind := P.commonRadical_output_ne_zero_of_translations (fun v ↦ vertex_of_cubic_translations hom v) full frame
  have weight (a b : k) (live : a*b*(a+b)≠0) :
      ‖term a b‖≤((compatibleCentres P (a+b) (l+(a*b/(a+b)) • D)).card:ℝ)*Q^5 := by
    have den := (mul_ne_zero_iff.mp live).2
    rw [show term a b=slice a b from ite_eq_left live]
    dsimp only [slice,S]
    rw [←regularDirection_mask P,normalCentre_fixedPair ψ hom (regularDirection P) (regularDirection P) h w a b den,
      norm_mul,AddChar.norm_apply,one_mul]
    let r := b/(a+b)
    let U := (a+b)*r*(1-r)
    have scale : U=a*b/(a+b) := by dsimp [U,r]; field_simp; ring
    let f := w+U • gradientAt F h
    have freq : front (m:=7) (n:=2) f=l+U • D := rfl
    have bd := tangentPlane_bound ψ nt odd P model (m:=4) (by omega) den (front (m:=7) (n:=2) f)
      (back (m:=7) (n:=2) f) (fun t ↦ regularDirection P (t-r • back (m:=7) h))
      (fun t ↦ regularDirection P (t+(1-r) • back (m:=7) h))
    exact bd.trans_eq (by rw [freq,scale]; norm_num [Q])
  have compatible (a b : k) (hit : term a b≠0) : a*b*(a+b)≠0 ∧
      (compatibleCentres P (a+b) (l+(a*b/(a+b)) • D)).Nonempty := by
    have live : a*b*(a+b)≠0 := fun z ↦ hit (ite_eq_right (not_not.mpr z))
    refine ⟨live,ne_empty_iff_nonempty.mp ?_⟩
    intro gone
    have bd := weight a b live
    rw [gone,card_empty,Nat.cast_zero,zero_mul] at bd
    exact hit (norm_eq_zero.mp (le_antisymm bd (norm_nonneg _)))
  have each (a : k) : ‖∑ b : k,term a b‖≤4*Q^5 := by
    by_cases alive : ∃ b,term a b≠0
    swap
    · push Not at alive
      rw [sum_eq_zero (fun b _ ↦ alive b),norm_zero]
      positivity
    obtain ⟨b,hit⟩ := alive
    obtain ⟨live,on⟩ := compatible a b hit
    have only (c : k) (diff : c≠b) : term a c=0 := by
      by_contra other
      obtain ⟨live',on'⟩ := compatible a c other
      have same := V.uniqueScale hom model h l outside on' on
      have d1 := (mul_ne_zero_iff.mp live).2
      have d2 := (mul_ne_zero_iff.mp live').2
      have na := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp live).1).1
      apply diff
      apply mul_left_cancel₀ na
      field_simp [d1,d2] at same
      linear_combination same
    rw [sum_eq_single b (fun c _ diff ↦ only c diff) (fun no ↦ False.elim (no (mem_univ b)))]
    have cnt : ((compatibleCentres P (a+b) (l+(a*b/(a+b)) • D)).card:ℝ)≤4 := by
      exact_mod_cast compatibleCentres_card_four P (by omega) ind (mul_ne_zero_iff.mp live).2 _
    exact (weight a b live).trans (mul_le_mul_of_nonneg_right cnt (pow_nonneg pos.le 5))
  rw [read,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum fun a _ ↦ each a)) (sq_nonneg _)).trans_eq
  simp only [sum_const,card_univ,nsmul_eq_mul]
  change Q⁻¹^2*(Q*(4*Q^5))=4*Q^4
  field_simp

end DimensionGrowth.RegularRadical
