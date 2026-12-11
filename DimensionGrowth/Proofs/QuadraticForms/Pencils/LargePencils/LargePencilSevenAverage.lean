/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilSmallRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilOddScaleWeil
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilOddRegularRay
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalPlaneDeletion
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilSmallRows

/-! The seven-variable regular tangent pencil, on each fixed scalar pair
and after the original two-scalar normalization. -/
public noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.Pencil
open ZeroCentre (regularMember)
set_option quotPrecheck false

/-- Every nonopposite pair of scalars costs at most C q^5 on the regular
centres with both original endpoint masks. No frequency is excluded. -/
theorem sevenRegular_fixedPair : ∃ (D : ℝ) (p₀ : ℕ), 0<D ∧ ∀ (k : Type) [Field k] [Fintype k],
    p₀<ringChar k → ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ (F : Poly k (7+2)) (P : Pencil k 7),
    F.IsHomogeneous 3 → P.regular →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (h w : Vec k (7+2)) (a b : k), a+b≠0 →
    let S := {x | regularMember P (back (m:=7) (n:=2) x)}
    ‖phaseSum ψ {x | appendMask S h x ∧ regularMember P (back (x+(b/(a+b)) • h))}
      (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x)‖≤D*(residueSize k)^5 := by
  obtain ⟨C,p,pos,ray⟩ := sevenRegularRay_of_scale RegularPencil.oddScaleWeil
  refine ⟨2*C+14,max 3 p,by positivity,?_⟩
  intro k _ _ high ψ nt F P hom regular model h w a b den S
  have char : 3<ringChar k := (le_max_left ..).trans_lt high
  have nz (i : ℕ) (pos : 0 < i) (small : i≤3) : (i:k)≠0 := fun eq ↦
    (small.trans_lt char).not_ge (Nat.le_of_dvd pos ((ringChar.spec k i).mp eq))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  rw [regularCentre_fixedPair ψ hom P h w a b den,norm_mul,AddChar.norm_apply,one_mul]
  let r := b/(a+b)
  let f := w+((a+b)*r*(1-r)) • gradientAt F h
  let v := front (n:=2) f
  let l := back (m:=7) f
  let g (t : Vec k 2) := if regularMember P t then rayTangentSum ψ F t (a+b) 1 v l else 0
  let Q := residueSize k
  have qo : 1≤Q := by
    change (1:ℝ)≤(Fintype.card k:ℝ)
    exact_mod_cast Fintype.card_pos (α:=k)
  have qp : 0<Q := zero_lt_one.trans_le qo
  have zero : ¬regularMember P 0 := by
    simp [regularMember,Pencil.matrix]
  have nzs {s : k} (ns : s≠0) (y : Vec k 2) : regularMember P (s • y) ↔ regularMember P y := by
    simp [regularMember,Pencil.matrix_smul,ns]
  have normRay (q : Vec k 2) : ‖∑ s : k,if s=0 then 0 else g (s • q)‖≤C*Q^4 := by
    by_cases reg : regularMember P q
    · have eq (s : k) : (if s=0 then 0 else g (s • q))=(if s=0 then 0 else rayTangentSum ψ F q (a+b) s v l) := by
        by_cases ns : s=0
        · simp [ns]
        · simp [ns,g,(nzs ns q).mpr reg,rayTangentSum]
      simp_rw [eq]
      exact ray k (by omega) ψ nt F P model q (a+b) den reg v l
    · have dead (s : k) : (if s=0 then 0 else g (s • q))=0 := by
        by_cases ns : s=0 <;> simp [ns,g,reg,nzs]
      simp_rw [dead]
      simp only [sum_const_zero,norm_zero]
      positivity
  have plane := originalPlaneRay_bound g (by simp [g,zero]) (C*Q^4) normRay
  have amp (t : Vec k 2) : ‖g t‖≤Q^(7/2:ℝ) := by
    by_cases reg : regularMember P t
    · have bd := rayTangent_norm_le ψ nt (by omega) P model t (by simpa using den : (a+b)*1≠0) v l
      have rank : (P.matrix t).rank=7 := by simpa using rank_of_det_ne_zero reg
      rw [rank] at bd
      simpa [g,reg,Q,show (7:ℝ)-7/2=7/2 by norm_num] using bd
    · simpa only [g,ite_eq_right reg,norm_zero] using Real.rpow_nonneg qp.le (7/2:ℝ)
  let mask := rayEndpointPair P (back (m:=7) h) r
  have err := endpointPlaneDeletion P regular (back (m:=7) h) r g _ (Real.rpow_nonneg qp.le _) amp
  have bound : ‖∑ t : Vec k 2,if mask t then g t else 0‖≤(2*C+14)*Q^5 := by
    apply (norm_le_norm_sub_add _ (∑ t,g t)).trans
    apply (add_le_add err plane).trans
    have pow : Q^(7/2:ℝ)≤Q^4 := by rw [←Real.rpow_natCast Q 4]; exact Real.rpow_le_rpow_of_exponent_le qo (by norm_num)
    change ((2*7:ℕ):ℝ)*Q*Q^(7/2:ℝ)+(Q+1)*(C*Q^4)≤_
    norm_num
    nlinarith only [mul_le_mul_of_nonneg_left pow (by positivity : 0≤14*Q),
      mul_le_mul_of_nonneg_right qo (by positivity : 0≤C*Q^4)]
  apply le_trans (le_of_eq (congrArg norm (Finset.sum_congr rfl (fun t _ ↦ ?_)))) bound
  by_cases reg : regularMember P t <;> by_cases keep : mask t <;> simp_all only [mask,g,r,v,l,f,
    and_true,and_false,ite_true,ite_false]

/-- Uniform seven-variable regular-centre bound with the original
two-scalar normalization. -/
theorem sevenRegularAverage_proved : sevenRegularAverage := by
  obtain ⟨C,p,pos,estimate⟩ := sevenRegular_fixedPair
  refine ⟨C,p,pos.le,?_⟩
  intro k _ _ high P F ψ nt geo regular _ model h w _
  rw [regularCentre_eq_average]
  apply average_norm_le
  calc
    _ ≤ ∑ _a : Vec k 2,C*(residueSize k)^5 := by
      apply sum_le_sum
      intro a _
      by_cases live : a 0*a 1*(a 0+a 1)≠0
      · simpa only [regularPairTerm,ite_eq_left live] using estimate k high ψ nt F P geo.1 regular model h w
          (a 0) (a 1) (mul_ne_zero_iff.mp live).2
      · simp only [regularPairTerm,ite_eq_right live,norm_zero]
        exact mul_nonneg pos.le (pow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by simp [Vec,residueSize]

end DimensionGrowth.Pencil
