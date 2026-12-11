/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SevenVariables.SevenPencilHyperplaneRegular
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalGenericPair
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilRegularCentre

/-! The seven-variable regular barycentre estimate allows the original
endpoint mask to include singular members of the pencil. Only regular
barycentres contribute to the endpoint comparison. -/
public noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.Pencil
open ZeroCentre (regularMember)
open MovingRadical (genericPairTerm)

theorem sevenRegular_wideEndpointPair : ∃ (C : ℝ) (p₀ : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],
    p₀<ringChar k → ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (F : Poly k (7+2)) (P : Pencil k 7),
    F.IsHomogeneous 3 → P.regular →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (mask : Vec k 2 → Prop),(∀ t,regularMember P t → mask t) →
    ∀ (h w : Vec k (7+2)) (s : Vec k 2),
    ‖genericPairTerm ψ F mask (regularMember P) h w s‖≤C*(residueSize k)^5 := by
  obtain ⟨C,p,cp,pair⟩ := sevenRegular_fixedPair
  refine ⟨C+21,max p 3,by positivity,?_⟩
  intro k _ _ char ψ nt F P hom reg model mask wide h w s
  let q := residueSize k
  have one : 1≤q := by
    change (1:ℝ)≤(Fintype.card k:ℝ)
    exact_mod_cast Fintype.card_pos (α:=k)
  by_cases live : s 0*s 1*(s 0+s 1)≠0
  swap
  · rw [genericPairTerm,ite_eq_right live,norm_zero]
    exact mul_nonneg (by positivity) (pow_nonneg (Nat.cast_nonneg _) _)
  have high : 3<ringChar k := (le_max_right ..).trans_lt char
  have nz (i : ℕ) (pos : 0 < i) (small : i≤3) : (i:k)≠0 := fun eq ↦
    (small.trans_lt high).not_ge (Nat.le_of_dvd pos ((ringChar.spec k i).mp eq))
  let _ : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let _ : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  let σ := s 0+s 1
  let r := s 1/σ
  let f := w+(σ*r*(1-r)) • gradientAt F h
  let d := back (m:=7) (n:=2) h
  let g (t : Vec k 2) := rayTangentSum ψ F t σ 1 (front (n:=2) f) (back (m:=7) f)
  let good (t : Vec k 2) := regularMember P t ∧ rayEndpointPair P d r t
  let keep (t : Vec k 2) := regularMember P t ∧ mask (t-r • d) ∧ mask (t+(1-r) • d)
  have den : σ≠0 := right_ne_zero_of_mul live
  have incl {t} (h : good t) : keep t := ⟨h.1,wide _ h.2.1,wide _ h.2.2⟩
  have amp (t : Vec k 2) (on : keep t) : ‖g t‖≤q^4 := by
    have bd := rayTangent_norm_le ψ nt (by omega) P model t (by simpa using den : σ*1≠0)
      (front (n:=2) f) (back (m:=7) f)
    have rk : (P.matrix t).rank=7 := by simpa using rank_of_det_ne_zero on.1
    rw [rk] at bd
    exact bd.trans ((Real.rpow_le_rpow_of_exponent_le one (show (7:ℝ)-7/2≤4 by norm_num)).trans_eq
      (Real.rpow_natCast q 4))
  have old := pair k ((le_max_left ..).trans_lt char) ψ nt F P hom reg model h w _ _ den
  dsimp only at old
  rw [regularCentre_fixedPair ψ hom P h w _ _ den,norm_mul,AddChar.norm_apply,one_mul] at old
  change ‖∑ t : Vec k 2,if good t then g t else 0‖≤C*q^5 at old
  have err : ‖(∑ t : Vec k 2,if keep t then g t else 0)-∑ t : Vec k 2,if good t then g t else 0‖≤21*q^5 := by
    rw [←sum_sub_distrib]
    calc
      _ ≤ ∑ t : Vec k 2,if ¬good t then q^4 else 0 := by
        apply (norm_sum_le ..).trans (sum_le_sum _)
        intro t _
        by_cases yes : good t
        · simp [yes,incl yes]
        by_cases on : keep t
        · simp [yes,on,amp t on]
        · simp [yes,on];positivity
      _ = ((univ.filter (fun t : Vec k 2 ↦ ¬good t)).card:ℝ)*q^4 := by rw [←sum_filter,sum_const,nsmul_eq_mul]
      _ ≤ (21*q)*q^4 := mul_le_mul_of_nonneg_right (by
        change _≤(21:ℝ)*(Fintype.card k:ℝ)
        exact_mod_cast threeDeterminants_card P reg d r) (by positivity)
      _ = 21*q^5 := by ring
  rw [genericPairTerm,ite_eq_left live,normalCentre_fixedPair ψ hom mask (regularMember P) h w _ _ den,
    norm_mul,AddChar.norm_apply,one_mul]
  change ‖∑ t : Vec k 2,if keep t then g t else 0‖≤_
  exact (norm_le_norm_sub_add _ (∑ t : Vec k 2,if good t then g t else 0)).trans
    ((add_le_add err old).trans_eq (by ring))

end DimensionGrowth.Pencil
