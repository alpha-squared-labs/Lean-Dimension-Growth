/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.IsotropicPencils.AnisotropicAxisPencil
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRankTwoFixedPair
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRootLines
import DimensionGrowth.Proofs.Arithmetic.Divisibility.DilationPrimeAvoidance
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! When the common radical is zero, anisotropy gives a generically
invertible ground pencil. The binary determinant bounds the number of
rank-deficient centres on the actual field. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
open Pencil MovingRadical RegularRadical

theorem pencil_fixedPair_anisotropicNoRadical {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    {m : ℕ} (width : 5≤m) (size : m≤Fintype.card k) (P : Pencil k m) {F : Poly k (m+2)} (hom : F.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (two : P.M₁.rank≤2) (anis : ∀ v,quad P.M₁ v=0 → P.M₁ *ᵥ v=0) (dim : finrank k P.commonRadical=0)
    (mask : Vec k 2 → Prop) (ψ : AddChar k ℂ) (nt : ψ≠1) (h w : Vec k (m+2)) (s : Vec k 2) :
    ‖genericPairTerm ψ F mask (fun t ↦ t 0≠0) h w s‖≤((m+1:ℕ):ℝ)*residueSize k^((m:ℝ)/2+2) := by
  have high : ∃ t,P.M₁.rank<(P.matrix t).rank := by
    refine ⟨![1,0],?_⟩
    have low := pencil_independentMember_rankCost P ![1,0] (by simp)
    omega
  obtain ⟨p,_,_,peak,_⟩ := pencil_anisotropicAxis_peak P size high anis
  have mx : (P.matrix p).rank=m := by omega
  have reg : P.regular := ⟨p,((mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr
    (mx.trans (Fintype.card_fin _).symm))).map detMonoidHom).ne_zero⟩
  let good (t : Vec k 2) := t 0≠0 ∧ (P.matrix t).det≠0
  let bad (t : Vec k 2) := t 0≠0 ∧ (P.matrix t).det=0
  have split : genericPairTerm ψ F mask (fun t ↦ t 0≠0) h w s=
      genericPairTerm ψ F mask good h w s+genericPairTerm ψ F mask bad h w s := by
    unfold genericPairTerm
    split_ifs
    swap
    · simp
    simp only [phaseSum,Set.mem_ofPred_eq,←sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases z : (P.matrix (back (m:=m) (n:=2) (x+(s 1/(s 0+s 1)) • h))).det=0 <;> simp [good,bad,z]
  let Q := residueSize k
  have pos : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have odd : ringChar k≠2 := fun eq ↦ NeZero.ne (2:k) (by simpa using (ringChar.spec k 2).2 (by rw [eq]))
  have goodCap (σ:k) (_:σ≠0) (v : Vec k m) : ((commonCentres P good σ v).card:ℝ)≤Q^2 := by
    have n : (commonCentres P good σ v).card≤(Fintype.card k)^2 := by simpa using (commonCentres P good σ v).card_le_univ
    change _≤(Fintype.card k:ℝ)^2
    exact_mod_cast n
  have a := pencil_fixedPair_of_rankLower ψ nt odd hom P model mask good (r:=m)
    (fun t ht ↦ by simpa using (rank_of_det_ne_zero ht.2).ge) (Q^2) (sq_nonneg _) goodCap h w s
  let D := (pencilPolynomial P).det
  let Z := univ.filter (fun t : Vec k 2 ↦ eval t D=0)
  have count := injectiveGrid_zeroCount (n:=1) (id : k → k) Function.injective_id rfl Fintype.card_pos D
    (SixRegular.memberDeterminant_nonzero P reg)
  have card : Z.card≤m*Fintype.card k := (by simpa [Z] using count : Z.card≤D.totalDegree*Fintype.card k).trans
    (Nat.mul_le_mul_right _ (SixRegular.memberDeterminant_homogeneous P).totalDegree_le)
  have badCap (σ:k) (_:σ≠0) (v : Vec k m) : ((commonCentres P bad σ v).card:ℝ)≤m*Q := by
    have sub : commonCentres P bad σ v⊆Z := by
      intro t ht
      simp only [commonCentres,mem_filter,mem_univ,true_and] at ht
      exact mem_filter.mpr ⟨mem_univ _,(SixRegular.memberDeterminant_eval P t).trans ht.1.2⟩
    change _≤(m:ℝ)*(Fintype.card k:ℝ)
    exact_mod_cast (card_le_card sub).trans card
  have b := pencil_fixedPair_of_rankLower ψ nt odd hom P model mask bad (r:=m-2) (fun t ht ↦ by
    have cost := pencil_independentMember_rankCost P t ht.1;omega) ((m:ℝ)*Q) (by positivity) badCap h w s
  have e₁ : (m:ℝ)-m/2=(m:ℝ)/2 := by ring
  have e₂ : (m:ℝ)-(m-2:ℕ)/2=(m:ℝ)/2+1 := by rw [Nat.cast_sub (by omega : 2≤m)];push_cast;ring
  rw [split]
  apply (norm_add_le ..).trans ((add_le_add a b).trans_eq _)
  change Q^2*Q^((m:ℝ)-m/2)+m*Q*Q^((m:ℝ)-(m-2:ℕ)/2)=((m+1:ℕ):ℝ)*Q^((m:ℝ)/2+2)
  rw [e₁,e₂,Real.rpow_add pos,Real.rpow_add pos,Real.rpow_one,Real.rpow_two]
  push_cast
  ring

end DimensionGrowth
