/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianPairing
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitZeroSpectrum
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence

/-! Reciprocity for nonzero Hermitian frequencies in the original
residue coordinates, and the exact transform of the rank-one cone.
The signed weight is measured over the residue field. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

def determinantPairedCorrelation {k V : Type} [Field k] [AddCommGroup V] [Fintype V]
    (ψ : AddChar k ℂ) (B : V → V → k) (g : V → ℂ) (h a : V) : ℂ :=
  ∑ x : V,g (x+h)*g x*ψ (B a x)

theorem determinantPaired_shiftSpectrum {k V : Type} [Field k] [AddCommGroup V] [Fintype V]
    (ψ : AddChar k ℂ) (B : V → V → k) (sym : ∀ x y,B x y=B y x)
    (add : ∀ a x y,B a (x+y)=B a x+B a y) (N : ℂ)
    (orth : ∀ w,(∑ a : V,ψ (B a w))=if w=0 then N else 0) (g : V → ℂ)
    (even : ∀ x,g (-x)=g x) (h a : V) :
    N*determinantPairedCorrelation ψ B g h a=
      ∑ y : V,determinantPairedFT ψ B g (y+a)*determinantPairedFT ψ B g y*ψ (B h y) := by
  have expand (y : V) : determinantPairedFT ψ B g (y+a)*determinantPairedFT ψ B g y*ψ (B h y)=
      ∑ x : V,∑ z : V,((g x*g z)*ψ (B a x))*ψ (B y (x+z+h)) := by
    unfold determinantPairedFT
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    rw [add x y a,sym x y,sym x a,sym z y,sym h y,add y (x+z) h,add y x z]
    simp only [AddChar.map_add_eq_mul]
    ring
  symm
  simp_rw [expand]
  rw [Finset.sum_comm,determinantPairedCorrelation,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,orth]
  rw [Finset.sum_eq_single (-(x+h))]
  · rw [ite_eq_left (by abel : x+ -(x+h)+h=0),even]
    ring
  · intro z _ off
    have ne : x+z+h≠0 := fun eq ↦ off (by linear_combination (norm:=abel) eq)
    rw [ite_eq_right ne,mul_zero]
  · simp

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

def hermitianLowMask (U : Vec k 9 →ₗ[k] Mat E 3) (x : Vec k 9) : ℂ :=
  if (U x).rank≤1 then 1 else 0

def hermitianLowWeight (k : Type) [Fintype k] (M : Mat E 3) : ℂ :=
  let q : ℂ := Fintype.card k
  if M.rank=3 then 0 else if M.rank=2 then 1 else if M.rank=1 then 1-q else q^2-q+1

def hermitianLowCorrection (U : Vec k 9 →ₗ[k] Mat E 3) (x : Vec k 9) : ℂ :=
  let q : ℂ := Fintype.card k
  (q^6-q^5)*hermitianLowMask U x+(if x=0 then -q^7+q^6 else 0)

omit [Fintype E] in
theorem hermitianFrame_centered (F : Poly k 9) (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (x : Vec k 9) :
    centered F Set.univ x=(if (U x).det=0 then 1 else 0)-(Fintype.card k:ℂ)⁻¹ := by
  obtain ⟨d,nonzero,eval⟩ := pres.2.2.2
  have hit : MvPolynomial.eval x F=0 ↔ (U x).det=0 := by
    rw [←(algebraMap k E).injective.eq_iff,map_zero,eval,mul_eq_zero]
    exact or_iff_right nonzero
  simp only [centered,Set.mem_univ,ite_true,hit]

omit [Fintype E] in
theorem hermitianFrame_centeredEven (F : Poly k 9) (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (x : Vec k 9) :
    centered F Set.univ (-x)=centered F Set.univ x := by
  simp [hermitianFrame_centered F U pres,map_neg,Matrix.det_neg]

theorem hermitianFrame_singleCorrection (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1) (x : Vec k 9) :
    let q : ℂ := Fintype.card k
    determinantPairedFT ψ (hermitianFramePair U) (centered F Set.univ) x=
      q^4*centered F Set.univ x+hermitianLowCorrection U x := by
  intro q
  have nz : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have low : x=0 ↔ (U x).rank=0 := by
    rw [←show U x=0 ↔ (U x).rank=0 by rw [←determinantFrame_rankLtOne]; omega]
    exact ⟨fun eq ↦ eq ▸ U.map_zero,fun eq ↦ pres.1 (eq.trans U.map_zero.symm)⟩
  rw [hermitianFramePair_singleSpectrum deg F U pres ψ nt x,hermitianFrame_centered F U pres x]
  simp only [low,hermitianLowCorrection,hermitianLowMask,determinantSplit_singularRank]
  have cap := (U x).rank_le_width
  interval_cases rk : (U x).rank <;> norm_num [q,mul_sub] <;> dsimp only [q] at nz <;> field_simp <;> ring

theorem hermitianFrame_lowSpectrum [NeZero (2:E)] (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1) (a : Vec k 9) :
    let q : ℂ := Fintype.card k
    determinantPairedFT ψ (hermitianFramePair U) (hermitianLowMask U) a=
      -q^2+q+q^3*hermitianLowWeight k (U a) := by
  intro q
  let B := hermitianFramePair U
  let g := centered F Set.univ
  let m := hermitianLowMask U
  let c := q^6-q^5
  let b := -q^7+q^6
  have expand (x : Vec k 9) : determinantPairedFT ψ B g x*ψ (B x a)=
      q^4*(g x*ψ (B x a))+c*(m x*ψ (B x a))+(if x=0 then b else 0) := by
    rw [show determinantPairedFT ψ B g x=q^4*g x+hermitianLowCorrection U x from
        hermitianFrame_singleCorrection deg F U pres ψ nt x]
    change (q^4*g x+(c*m x+(if x=0 then b else 0)))*ψ (B x a)=_
    by_cases z : x=0
    · subst x
      simp only [B,hermitianFramePair,map_zero,zero_mul,trace_zero,AddChar.map_zero_eq_one,mul_one,ite_true]
      ring
    · simp only [z,ite_false,add_zero]
      ring
  have inv := determinantPaired_inversion ψ B (hermitianFramePair_symmetric U) (hermitianFramePair_add U)
    (q^9) (by intro x; by_cases z : x=0 <;> simpa only [B,q,z,ite_true,ite_false] using hermitianFramePair_orthogonality deg F U pres ψ nt x) g a
  change (∑ x : Vec k 9,determinantPairedFT ψ B g x*ψ (B x a))=q^9*g (-a) at inv
  simp_rw [expand,Finset.sum_add_distrib,←Finset.mul_sum] at inv
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at inv
  change q^4*determinantPairedFT ψ B g a+c*determinantPairedFT ψ B m a+b=q^9*g (-a) at inv
  have zn : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have on : q≠1 := by dsimp only [q]; exact_mod_cast (Fintype.one_lt_card (α:=k)).ne'
  have cn : c≠0 := by dsimp only [c]; rw [show q^6-q^5=q^5*(q-1) by ring]; exact mul_ne_zero (pow_ne_zero 5 zn) (sub_ne_zero.mpr on)
  apply mul_left_cancel₀ cn
  rw [show g (-a)=g a from hermitianFrame_centeredEven F U pres a,
    show determinantPairedFT ψ B g a=q^4*g a+hermitianLowCorrection U a from hermitianFrame_singleCorrection deg F U pres ψ nt a] at inv
  change c*determinantPairedFT ψ B m a=_
  rw [show c*determinantPairedFT ψ B m a=q^9*g a-q^4*(q^4*g a+hermitianLowCorrection U a)-b by linear_combination inv]
  have low : a=0 ↔ (U a).rank=0 := by
    rw [←show U a=0 ↔ (U a).rank=0 by rw [←determinantFrame_rankLtOne]; omega]
    exact ⟨fun eq ↦ eq ▸ U.map_zero,fun eq ↦ pres.1 (eq.trans U.map_zero.symm)⟩
  simp only [g,hermitianFrame_centered F U pres,determinantSplit_singularRank,hermitianLowCorrection,hermitianLowMask,
    hermitianLowWeight,low,c,b,q]
  have cap := (U a).rank_le_width
  interval_cases rk : (U a).rank <;> norm_num <;> dsimp only [q] at zn <;> field_simp <;> ring

end DimensionGrowth
