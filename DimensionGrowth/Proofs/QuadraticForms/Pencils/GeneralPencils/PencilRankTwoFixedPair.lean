/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRankTwoWideCentres
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalGenericPair
import all DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalGenericCentre
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightGroundPencil
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilCommonRadicalOutput

/-! Fixed scalar pairs on the true off-axis centre locus. The three
possible dimensions of a positive common radical give different bounds
for the number of compatible binary centres. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
open Pencil MovingEightPair MovingRadical RegularRadical

theorem pencil_fixedPair_of_rankLower {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] {m r : ℕ}
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) {F : Poly k (m+2)} (hom : F.IsHomogeneous 3)
    (P : Pencil k m) (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (mask keep : Vec k 2 → Prop) (rank : ∀ t,keep t → r≤(P.matrix t).rank) (A : ℝ) (nn : 0≤A)
    (cap : ∀ σ : k,σ≠0 → ∀ v : Vec k m,((commonCentres P keep σ v).card:ℝ)≤A) (h w : Vec k (m+2)) (p : Vec k 2) :
    ‖genericPairTerm ψ F mask keep h w p‖≤A*residueSize k^((m:ℝ)-r/2) := by
  let Q := residueSize k
  have one : 1≤Q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  by_cases hit : p 0*p 1*(p 0+p 1)≠0
  swap
  · rw [genericPairTerm,ite_eq_right hit,norm_zero];exact mul_nonneg nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have den := right_ne_zero_of_mul hit
  rw [genericPairTerm,ite_eq_left hit,normalCentre_fixedPair ψ hom mask keep h w _ _ den,norm_mul,AddChar.norm_apply,one_mul]
  let σ := p 0+p 1
  let ρ := p 1/σ
  let v := front (n:=2) (w+(σ*ρ*(1-ρ)) • gradientAt F h)
  let l := back (m:=m) (w+(σ*ρ*(1-ρ)) • gradientAt F h)
  let test (t : Vec k 2) := keep t ∧ mask (t-ρ • back (m:=m) h) ∧ mask (t+(1-ρ) • back (m:=m) h)
  let term (t : Vec k 2) := if test t then rayTangentSum ψ F t σ 1 v l else 0
  let T := commonCentres P keep σ v
  change ‖∑ t,term t‖≤_
  have vanish (t : Vec k 2) (no : t∉T) : term t=0 := by
    by_cases yes : test t
    swap
    · exact ite_eq_right yes
    rw [show term t=_ from ite_eq_left yes]
    have bad : ¬∀ a∈P.commonRadical,σ*eval t (radicalOutput P a)+dot v a=0 :=
      fun ok ↦ no (mem_filter.mpr ⟨mem_univ _,yes.1,ok⟩)
    push Not at bad
    obtain ⟨a,rad,live⟩ := bad
    apply rayTangent_offRadical ψ nt odd P model t σ 1 v l
    refine ⟨a,(iInf_le (fun q : Vec k 2 ↦ (P.matrix q).mulVecLin.ker) t) rad,?_⟩
    change (((σ*1^2) • (fun i ↦ eval t (P.b i))+v) ⬝ᵥ a)≠0
    rw [one_pow,mul_one,add_dotProduct,smul_dotProduct,smul_eq_mul]
    rwa [RegularRadical.output_eval] at live
  rw [←sum_subset (subset_univ T) (fun t _ h ↦ vanish t h)]
  have per (t : Vec k 2) (_ : t∈T) : ‖term t‖≤Q^((m:ℝ)-r/2) := by
    by_cases yes : test t
    · rw [show term t=_ from ite_eq_left yes]
      have le : (r:ℝ)≤(P.matrix t).rank := by exact_mod_cast rank t yes.1
      exact (rayTangent_norm_le ψ nt odd P model t (by simpa using den : σ*1≠0) v l).trans
        (Real.rpow_le_rpow_of_exponent_le one (by linarith))
    · rw [show term t=0 from ite_eq_right yes,norm_zero];exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  apply (norm_sum_le ..).trans ((sum_le_sum per).trans _)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (cap σ den v) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem pencil_rankTwo_pair_of_budget {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    {m R : ℕ} (P : Pencil k m) {F : Poly k (m+2)} (hom : F.IsHomogeneous 3) (full : effective F=m+2)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (two : P.M₁.rank≤2) (ranks : ∀ t : Vec k 2,t 0≠0 → R≤(P.matrix t).rank) (β : ℝ)
    (budget : ∀ f : ℕ,f=finrank k P.commonRadical → f≤3 → (m:ℝ)-((max R (m-f-2):ℕ):ℝ)/2+(if f=0 then 2 else if f≤2 then 1 else 0)≤β)
    (mask : Vec k 2 → Prop) (ψ : AddChar k ℂ) (nt : ψ≠1) (h w : Vec k (m+2)) (p : Vec k 2) :
    ‖genericPairTerm ψ F mask (fun t ↦ t 0≠0) h w p‖≤4*residueSize k^β := by
  let keep (t : Vec k 2) := t 0≠0
  let Q := residueSize k
  have qp : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have one : 1≤Q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have odd : ringChar k≠2 := fun eq ↦ NeZero.ne (2:k) (by simpa using (ringChar.spec k 2).2 (by rw [eq]))
  let E := splitEndpointCoordinates k m 2
  have frame : P.hasModel F := ⟨E.toLinearMap,E.surjective,fun x ↦ by
    have h := model (E x).1 (E x).2
    change eval (E.symm (E x)) F=_ at h
    rwa [E.symm_apply_apply] at h⟩
  have independent := P.commonRadical_output_ne_zero_of_translations (fun v ↦ vertex_of_cubic_translations hom v) full frame
  let f := finrank k P.commonRadical
  have small : f≤3 := pencil_commonRadical_finrank_of_output P independent
  let r := max R (m-f-2)
  have low (t : Vec k 2) (ht : keep t) : r≤(P.matrix t).rank := by
    have cost := pencil_independentMember_rankCost P t ht
    change m≤(P.matrix t).rank+P.M₁.rank+f at cost
    exact max_le (ranks t ht) (by omega)
  have finish (i : ℕ) (num : (m:ℝ)-r/2+i≤β)
      (cap : ∀ σ : k,σ≠0 → ∀ v : Vec k m,((commonCentres P keep σ v).card:ℝ)≤4*Q^i) := by
    have raw := pencil_fixedPair_of_rankLower ψ nt odd hom P model mask keep low (4*Q^i) (by positivity) cap h w p
    exact raw.trans ((show 4*Q^i*Q^((m:ℝ)-r/2)=4*Q^((m:ℝ)-r/2+i) by rw [Real.rpow_add qp,Real.rpow_natCast];ring).le.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one num) (by norm_num)))
  have num := budget f rfl small
  by_cases empty : f=0
  · apply finish 2 (by simpa only [empty,ite_true,r,Nat.cast_ofNat] using num)
    intro σ _ v
    have n : (commonCentres P keep σ v).card≤(Fintype.card k)^2 := by simpa using (commonCentres P keep σ v).card_le_univ
    have nn : ((commonCentres P keep σ v).card:ℝ)≤Q^2 := by change _≤(Fintype.card k:ℝ)^2;exact_mod_cast n
    linarith [sq_nonneg Q]
  by_cases middle : f≤2
  · apply finish 1 (by simpa only [empty,ite_false,middle,ite_true,r,Nat.cast_one] using num)
    obtain ⟨a,ha,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp (show 1≤f by omega))
    intro σ nz v
    have cut := pencil_commonCentres_card_of_output P a ha (independent a ha ne) keep nz v
    have nn : ((commonCentres P keep σ v).card:ℝ)≤2*Q := by change _≤2*(Fintype.card k:ℝ);exact_mod_cast cut
    rw [pow_one];linarith
  · apply finish 0 (by simpa only [empty,middle,ite_false,r,Nat.cast_zero] using num)
    have live (t) (ht : keep t) : ∃ a∈P.commonRadical,eval t (radicalOutput P a)≠0 := by
      by_contra! all
      exact middle (pencil_commonRadical_dim_atSilent P hom full model t ht all)
    intro σ nz v
    rw [pow_zero,mul_one]
    exact_mod_cast commonCentres_card_four P keep live (show 2≤f by omega) independent nz v

end DimensionGrowth
