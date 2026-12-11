/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.SegreHermitianTransverseSum
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.SegreHermitianNormShell
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-! On a proportional Hermitian frequency the original trace is a
linear Fourier sum on E × k with two endpoint and three scalar
exclusions. Their union has O(q²) rational points, uniformly also
at zero output. -/

@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

private theorem normDifference (deg : finrank k E=2) (u : E) :
    Algebra.norm k (u+1)-Algebra.norm k u=Algebra.trace k E u+1 := by
  have h := normShift deg (1:k) one_ne_zero (1:E) u
  simp [segreNormLinear,Algebra.traceForm_apply] at h
  linear_combination h

private theorem traceFibre_card (deg : finrank k E=2) (a : k) :
    (Finset.univ.filter fun u : E ↦ Algebra.trace k E u=a).card≤Fintype.card k := by
  let T := Algebra.trace k E
  have nz : T≠0 := by
    intro zero
    have ones : segreNormLinear (k:=k) (1:E)=0 := LinearMap.ext fun z ↦ by
      simpa [T,segreNormLinear,Algebra.traceForm_apply] using DFunLike.congr_fun zero z
    exact shellLinear_ne one_ne_zero ones
  have sur := LinearMap.surjective_iff_ne_zero.mpr nz
  have rank := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_self,deg] at rank
  obtain ⟨v,hv⟩ := sur a
  let Z := Finset.univ.filter (fun u : E ↦ T u=a)
  let f (u : Z) : T.ker := ⟨u.val-v,by rw [LinearMap.mem_ker,map_sub,(Finset.mem_filter.mp u.property).2,hv,sub_self]⟩
  have inj : Function.Injective f := fun u w eq ↦ Subtype.ext (sub_left_injective (congrArg Subtype.val eq))
  have count := Fintype.card_le_of_injective f inj
  rwa [Module.card_eq_pow_finrank (K:=k) (V:=T.ker),show finrank k T.ker=1 by omega,pow_one,Fintype.card_coe] at count

private theorem alignedHermitianSum (deg : finrank k E=2) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (a D : k) (L : Dual k E) (active : L≠0 ∨ D≠0) :
    ‖∑ z : E × k,if segreHermitianAlignedOpen a z then ψ (L z.1+D*z.2) else 0‖≤6*(residueSize k)^2 := by
  let q := residueSize k
  let keep (u : E) (s : k) := segreHermitianAlignedOpen a (u,s)
  let P (u : E) (s : k) := ψ (L u+D*s)
  let S (u : E) := ∑ s : k,if keep u s then P u s else 0
  let full (u : E) := ∑ s : k,P u s
  let bad := (Finset.univ.filter (fun u : E ↦ Algebra.trace k E u= -1))∪{0,-1}
  have cap : (bad.card:ℝ)≤q+2 := by
    have n : bad.card≤Fintype.card k+2 := (Finset.card_union_le ..).trans (Nat.add_le_add (traceFibre_card deg (-1:k)) Finset.card_le_two)
    dsimp only [q,residueSize];exact_mod_cast n
  have allz : (∑ u : E,full u)=0 := by
    dsimp only [full,P]
    simp only [AddChar.map_add_eq_mul,←Finset.mul_sum,←Finset.sum_mul,sum_char_linear ψ nt,sum_char_mul ψ nt]
    rcases active with h|h <;> simp [h]
  have diff (u : E) : ‖S u-full u‖≤(if u∈bad then q else 0)+3 := by
    dsimp only [S,full]
    rw [←Finset.sum_sub_distrib]
    apply (norm_sum_le ..).trans
    have one (s : k) : ‖(if keep u s then P u s else 0)-P u s‖≤1 := by split_ifs <;> simp [P,AddChar.norm_apply]
    by_cases hit : u∈bad
    · simp only [ite_eq_left hit]
      exact ((Finset.sum_le_sum (fun s _ ↦ one s)).trans_eq (by simp [q,residueSize] : (∑ _ : k,(1:ℝ))=q)).trans (by linarith)
    have info : Algebra.trace k E u≠ -1 ∧ u≠0 ∧ u≠ -1 := by simpa [bad,not_or,and_comm,and_left_comm,and_assoc] using hit
    have delta : Algebra.norm k (u+1)-Algebra.norm k u≠0 := fun eq ↦ info.1 (eq_neg_of_add_eq_zero_left ((normDifference deg u).symm.trans eq))
    let b := a*Algebra.norm k (u+1)/(Algebra.norm k (u+1)-Algebra.norm k u)
    let Z : Finset k := {0,a,b}
    have preserve (s : k) (hs : s∉Z) : keep u s := by
      have v : s≠0 ∧ s≠a ∧ s≠b := by simpa [Z] using hs
      refine ⟨info.2.1,fun z ↦ info.2.2 (eq_neg_of_add_eq_zero_left z),v.1,sub_ne_zero.mpr v.2.1.symm,?_⟩
      intro eq
      exact v.2.2 ((eq_div_iff delta).mpr (sub_eq_zero.mp eq).symm)
    simp only [ite_eq_right hit,zero_add]
    calc
      _ ≤ ∑ s : k,if s∈Z then (1:ℝ) else 0 := Finset.sum_le_sum fun s _ ↦ by
        by_cases hs : s∈Z
        · simpa only [ite_eq_left hs] using one s
        · simp [hs,preserve s hs]
      _ = (Z.card:ℝ) := by simp
      _ ≤ 3 := by exact_mod_cast (Finset.card_le_three : Z.card≤3)
  have eq : (∑ u : E,S u)=∑ u : E,(S u-full u) := by rw [Finset.sum_sub_distrib,allz,sub_zero]
  rw [Fintype.sum_prod_type]
  change ‖∑ u : E,S u‖≤_
  rw [eq]
  apply (norm_sum_le ..).trans ((Finset.sum_le_sum (fun u _ ↦ diff u)).trans ?_)
  have q1 : 1≤q := Nat.one_le_cast.mpr Fintype.card_pos
  calc
    _ = bad.card*q+3*q^2 := by simp [Finset.sum_add_distrib,q,residueSize,Module.card_eq_pow_finrank (K:=k) (V:=E),deg];ring
    _ ≤ (q+2)*q+3*q^2 := by gcongr
    _ ≤ 6*q^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr q1) (show 0≤q from zero_le_one.trans q1)]

/-- All singular outputs of a nonzero Hermitian displacement are
proportional or empty. For a proportional output this is the actual
original trace bound with its three frequency coordinates. -/
theorem segreHermitian_proportionalTrace (deg : finrank k E=2) (ψ : AddChar k ℂ) (nt : ψ≠1) (p : Vec E 2)
    (np : p≠0) (a : k) (d : Dual k (Vec E 4)) (w : Dual k (Vec E 2)) :
    let S := segreHermitianPairSum ψ p (algebraMap k E a • segreHermitianValue k p) d w
    ‖S‖≤(residueSize k)^3 ∧
      (w.comp (segreHermitianPointLine k p)≠0 ∨ d (segreHermitianValue k p)≠0 → ‖S‖≤6*(residueSize k)^2) := by
  let L := w.comp (segreHermitianPointLine k p)
  let D := d (segreHermitianValue k p)
  let T := ∑ z : E × k,if segreHermitianAlignedOpen a z then ψ (L z.1+D*z.2) else 0
  have eq : T=segreHermitianPairSum ψ p (algebraMap k E a • segreHermitianValue k p) d w := by
    unfold T segreHermitianPairSum
    rw [←Finset.sum_filter,←Finset.sum_filter]
    have bij := segreHermitian_proportionalFibre deg p np a
    apply Finset.sum_bij (fun z _ ↦ segreHermitianAlignedPoint p a z)
      (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,bij.1 (Finset.mem_filter.mp hz).2⟩)
      (fun _ h _ j e ↦ bij.2.1 (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp j).2 e)
    · intro y hy
      obtain ⟨z,on,value⟩ := bij.2.2 (Finset.mem_filter.mp hy).2
      exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,on⟩,value⟩
    · rintro ⟨u,s⟩ hz
      have pu := (Finset.mem_filter.mp hz).2.2.1
      have nn := (Algebra.norm_ne_zero_iff (R:=k)).mpr pu
      apply congrArg ψ
      change w (u • p)+d (segreHermitianValue k p)*s=s/Algebra.norm k (u+1)*d (segreHermitianValue k (u • p+p))+w (u • p)
      rw [show u • p+p=(u+1) • p from by rw [add_smul,one_smul],segreHermitianValue_scale deg,IsScalarTower.algebraMap_smul E,
        d.map_smul,smul_eq_mul]
      field_simp;ring
  dsimp only
  rw [←eq]
  refine ⟨(norm_sum_le ..).trans ?_,fun active ↦ alignedHermitianSum deg ψ nt a D L active⟩
  calc
    _ ≤ ∑ _ : E × k,(1:ℝ) := Finset.sum_le_sum fun z _ ↦ by split_ifs <;> simp [AddChar.norm_apply]
    _ = _ := by simp [residueSize,Module.card_eq_pow_finrank (K:=k) (V:=E),deg];ring

end DimensionGrowth
