/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianPairing
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitZeroSpectrum
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence

/-! Exact centered Hermitian correlations at the zero trace frequency.
The four single-factor eigenvalues determine the Fourier transform of
their squares on each nonzero displacement rank. -/

public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E] [NeZero (2:E)]

theorem matrixPresentation_hermitianZeroByRank (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ)
    (h l : Vec k 9) (nt : ψ≠1) (hnz : h≠0)
    (trace : ∀ x,algebraMap k E (dot l x)=((0:Mat E 3)*U x).trace) :
    let q : ℂ := Fintype.card k
    correlationFT ψ (centered F Set.univ) h l=
      if (U h).rank=1 then -q^7+3*q^6-4*q^5+3*q^4-3*q^3+2*q^2
      else if (U h).rank=2 then q^6-2*q^5+2*q^4-3*q^3+2*q^2 else -q^4+2*q^2 := by
  intro q
  let g := centered F Set.univ
  let B := hermitianFramePair U
  let f₀ := -q^7+2*q^6-q^5+q^4-q^3
  let f₁ := q^6-q^5+q^4-q^3
  let f₂ := q^4-q^3
  let f₃ := -q^3
  let γ := f₁+f₂
  let β := (f₂^2-γ*f₂)-(f₃^2-γ*f₃)
  let z := (f₀^2-f₁^2)-γ*(f₀-f₁)
  let c := f₃^2-γ*f₃+β*q⁻¹
  have ft (a : Vec k 9) : determinantPairedFT ψ B g a=
      if a=0 then f₀ else if (U a).rank=1 then f₁ else if (U a).rank=2 then f₂ else f₃ :=
    hermitianFramePair_singleSpectrum deg F U pres ψ nt a
  obtain ⟨d,dnz,eval⟩ := pres.2.2.2
  have singular (a : Vec k 9) : MvPolynomial.eval a F=0 ↔ (U a).det=0 := by
    rw [←(algebraMap k E).injective.eq_iff,map_zero,eval,mul_eq_zero]
    exact or_iff_right dnz
  have center (a : Vec k 9) : g a=(if (U a).rank<3 then 1 else 0)-q⁻¹ := by
    simp only [g,centered,Set.mem_univ,ite_true,singular,determinantSplit_singularRank,q]
  have even (a : Vec k 9) : g (-a)=g a := by
    simp only [g,centered,Set.mem_univ,ite_true,singular,map_neg,Matrix.det_neg]
    simp
  have positive (a : Vec k 9) (nz : a≠0) : (U a).rank≠0 := fun r ↦ nz
    (pres.1 (((determinantFrame_rankLtOne (U a)).mp (by omega)).trans U.map_zero.symm))
  have profile (a : Vec k 9) : (determinantPairedFT ψ B g a)^2=
      c+β*g a+γ*determinantPairedFT ψ B g a+(if a=0 then z else 0) := by
    rw [ft,center]
    by_cases az : a=0
    · subst a
      simp only [map_zero,rank_zero,show (0:ℕ)<3 by decide,ite_true,c,z,β,γ]
      ring
    simp only [az,ite_false,add_zero]
    have pos := positive a az
    have cap := (U a).rank_le_width
    interval_cases rk : (U a).rank
    · exact (pos rfl).elim
    all_goals norm_num [c,β,γ]
    all_goals ring
  have spec := determinantPaired_fourClassCorrelation ψ B (hermitianFramePair_symmetric U)
    (hermitianFramePair_add U) (q^9) (by
      intro w; by_cases wz : w=0 <;>
        simpa only [B,q,wz,ite_true,ite_false] using hermitianFramePair_orthogonality deg F U pres ψ nt w)
    g even c β γ z (by
      intro a; by_cases az : a=0 <;> simpa only [az,ite_true,ite_false] using profile a) h hnz
  have plain (x : Vec k 9) : dot l x=0 := (algebraMap k E).injective (by simpa using trace x)
  have corr : correlationFT ψ g h l=∑ x : Vec k 9,g (x+h)*g x := by
    simp only [correlationFT,singleFT,plain,AddChar.map_zero_eq_one,mul_one]
  change correlationFT ψ g h l=_
  rw [corr]
  have qnz : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero 9 qnz)
  rw [spec,ft,center,ite_eq_right hnz]
  have cap := (U h).rank_le_width
  have pos := positive h hnz
  interval_cases rk : (U h).rank
  · exact (pos rfl).elim
  all_goals norm_num [β,γ,z,f₀,f₁,f₂,f₃]
  all_goals field_simp [qnz]
  all_goals ring

end DimensionGrowth
