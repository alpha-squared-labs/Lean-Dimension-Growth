/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourRatioRay
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourConeDirections
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreScalarChange

/-! At fixed physical scalar U the original ratio and scale give a
square-root saving whenever the scalar endpoint phase varies. -/
public noncomputable section
open Module Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.NineRankFour
variable {k : Type} [Field k] [Fintype k]

theorem ratioCone (F : Poly k 9) (M : Mat k 6) (sym : M.IsSymm) (rk : M.rank=4)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (ess : quadricZeroCentreTangentEssential M B)
    (C : Poly k 3) (ch : C.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s C) x t)
    (v y : Vec k 6) (lift : M*ᵥy=v) (l : Vec k 3) (U H V j : k) (nu : U≠0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (active : 2*U*H+V≠0) :
    ‖∑ r : k,∑ t : Vec k 3,if r≠0 ∧ r≠1 ∧ t 0≠0 ∧ (t 0-r*j≠0 ∧ t 0+(1-r)*j≠0) then
      ψ (U*(1-2*r)*H-r*V)*quadricCentredRay F ψ (U/(r*(1-r))) v l t else 0‖
      ≤36*residueSize k^(13/2:ℝ) := by
  let T (r : k) (t : Vec k 3) := if r≠0 ∧ r≠1 ∧ t 0≠0 ∧ (t 0-r*j≠0 ∧ t 0+(1-r)*j≠0) then
    ψ (U*(1-2*r)*H-r*V)*quadricCentredRay F ψ (U/(r*(1-r))) v l t else 0
  let G (t : Vec k 3) := ∑ r : k,T r t
  have live (t : Vec k 3) (hit : G t≠0) : t 0≠0 ∧ quadricZeroCentreOutputs B t∈M.mulVecLin.range := by
    obtain ⟨r,_,hr⟩ := exists_ne_zero_of_sum_ne_zero hit
    have mask : r≠0 ∧ r≠1 ∧ t 0≠0 ∧ (t 0-r*j≠0 ∧ t 0+(1-r)*j≠0) := by by_contra h;exact hr (ite_eq_right h)
    refine ⟨mask.2.2.1,?_⟩
    by_contra no
    let σ := U/(r*(1-r))
    have ns : σ≠0 := div_ne_zero nu (mul_ne_zero mask.1 (sub_ne_zero.mpr mask.2.1.symm))
    have outside : v+σ • quadricZeroCentreOutputs B t∉M.mulVecLin.range := by
      intro on
      have sc := M.mulVecLin.range.sub_mem on (show v∈M.mulVecLin.range from ⟨y,lift⟩)
      rw [add_sub_cancel_left] at sc
      exact no ((Submodule.smul_mem_iff _ ns).mp sc)
    exact hr ((ite_eq_left mask).trans (mul_eq_zero_of_right _ (quadricCentredRay_vanish_of_incompatible F M sym B _
      model ψ nt odd σ ns v l t mask.2.2.1 outside)))
  have qp : 0<residueSize k := Nat.cast_pos.mpr Fintype.card_pos
  have per (q : Vec k 3) (first : q 0=1) (can : quadricZeroCentreOutputs B q∈M.mulVecLin.range) :
      ‖∑ u : k,G (u • q)‖≤9*residueSize k^(11/2:ℝ) := by
    obtain ⟨b,hb⟩ := can
    change ‖∑ u : k,∑ r : k,T r (u • q)‖≤_
    rw [sum_comm]
    simpa only [T,Pi.smul_apply,smul_eq_mul,first,mul_one] using
      ratioRay F M sym rk B bh C ch model q first b v y hb lift l U H V j nu ψ nt odd
        (Or.inr (Or.inr (Or.inl active)))
  change ‖∑ r : k,∑ t : Vec k 3,T r t‖≤_
  rw [sum_comm]
  apply (coneDirections M sym rk B bh ess G live _ (mul_nonneg (by norm_num) (Real.rpow_nonneg qp.le _)) per).trans_eq
  rw [show (13/2:ℝ)=1+11/2 by norm_num,Real.rpow_add qp,Real.rpow_one]
  ring

theorem physicalRatio [NeZero (2:k)] [NeZero (3:k)] (F : Poly k 9) (hom : F.IsHomogeneous 3) (M : Mat k 6)
    (sym : M.IsSymm) (rk : M.rank=4) (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (ess : quadricZeroCentreTangentEssential M B) (C : Poly k 3) (ch : C.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s C) x t)
    (h w : Vec k 9) (U : k) (nu : U≠0) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (y : Vec k 6) (lift : M*ᵥy=front (n:=3) (w+U • gradientAt F h))
    (active : 2*U*eval h F+dot w h≠0) :
    ‖∑ r∈quadricZeroCentreRatios k,quadricPhysicalPair F ψ h w ![U/r,U/(1-r)]‖≤36*residueSize k^(13/2:ℝ) := by
  let f := w+U • gradientAt F h
  let j := back (m:=6) (n:=3) h 0
  have bound := ratioCone F M sym rk B bh ess C ch model _ y lift (back (m:=6) f) U (eval h F) (dot w h) j nu ψ nt odd active
  apply le_trans _ bound
  apply le_of_eq
  congr 1
  rw [show quadricZeroCentreRatios k=univ.filter (fun r : k ↦ r≠0 ∧ r≠1) from rfl,sum_filter]
  apply sum_congr rfl;intro r _
  by_cases hr : r≠0 ∧ r≠1
  swap
  · rw [ite_eq_right hr];symm;apply sum_eq_zero;intro t _;exact ite_eq_right (fun h ↦ hr ⟨h.1,h.2.1⟩)
  obtain ⟨good,_,ratio⟩ := quadricZeroCentre_scalar_inverse U r nu hr.1 hr.2
  let s : Vec k 2 := ![U/r,U/(1-r)]
  have den : s 0+s 1=U/(r*(1-r)) := by
    change U/r+U/(1-r)=_
    field_simp [hr.1,sub_ne_zero.mpr hr.2.symm]
    ring
  have recover : (s 0+s 1)*r*(1-r)=U := by rw [den];field_simp [hr.1,sub_ne_zero.mpr hr.2.symm]
  change s 1/(s 0+s 1)=r at ratio
  rw [ite_eq_left hr,quadricPhysicalPair_centre hom ψ h w s good]
  simp only [ratio]
  simp only [recover]
  simp only [den,mul_sum,sub_eq_add_neg,f,j]
  apply sum_congr rfl;intro t _
  by_cases mask : t 0≠0 ∧ t 0+ -(r*(back (m:=6) (n:=3) h 0))≠0 ∧ t 0+(1 + -r)*(back (m:=6) (n:=3) h 0)≠0
  · rw [ite_eq_left mask,ite_eq_left (And.intro hr.1 (And.intro hr.2 mask))]
  · rw [ite_eq_right mask,ite_eq_right (fun h ↦ mask h.2.2),mul_zero]

end DimensionGrowth.NineRankFour
