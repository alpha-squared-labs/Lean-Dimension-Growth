/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianSpectrum
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantSymmetricFourier
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantTraceDual
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantSectionPresentations

/-! The symmetric Fourier pairing on the original nine residue
coordinates of a Hermitian presentation. Both the displacement and
the dual matrix use the same rational frame. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

def hermitianFramePair (U : Vec k 9 →ₗ[k] Mat E 3) (a x : Vec k 9) : k :=
  hermitianBaseProjection k E (U a*U x).trace

omit [Fintype k] [Fintype E] in
theorem hermitianFramePair_symmetric (U : Vec k 9 →ₗ[k] Mat E 3) (a x : Vec k 9) :
    hermitianFramePair U a x=hermitianFramePair U x a := by
  unfold hermitianFramePair
  rw [trace_mul_comm]

omit [Fintype k] [Fintype E] in
theorem hermitianFramePair_add (U : Vec k 9 →ₗ[k] Mat E 3) (a x y : Vec k 9) :
    hermitianFramePair U a (x+y)=hermitianFramePair U a x+hermitianFramePair U a y := by
  simp only [hermitianFramePair,map_add,mul_add,trace_add]

omit [Fintype E] in
theorem hermitianFramePair_frequency (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (h : Vec k 9) :
    frobeniusAdj (k:=k) (U h)=U h ∧ ∃ l : Vec k 9,
      (∀ x,algebraMap k E (dot l x)=(U h*U x).trace) ∧ ∀ x,hermitianFramePair U x h=dot l x := by
  have mem : U h∈Set.range U := ⟨h,rfl⟩
  rw [pres.2.1] at mem
  obtain ⟨l,rep⟩ := matrixPresentation_traceFrequency F U 0 pres (Or.inr deg) (U h) mem.1
  refine ⟨mem.1 deg,l,rep,fun x ↦ ?_⟩
  rw [hermitianFramePair_symmetric]
  simp only [hermitianFramePair,←rep,hermitianBaseProjection_algebraMap]

omit [Fintype E] in
theorem hermitianFramePair_orthogonality [NeZero (2:E)] (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (h : Vec k 9) :
    (∑ a : Vec k 9,ψ (hermitianFramePair U a h))=if h=0 then (Fintype.card k:ℂ)^9 else 0 := by
  obtain ⟨fixed,l,rep,pair⟩ := hermitianFramePair_frequency deg F U pres h
  by_cases hz : h=0
  · subst h
    simp [hermitianFramePair]
  have lnz : l≠0 := by
    intro zero
    apply hz
    apply pres.1
    rw [U.map_zero]
    apply hermitianTrace_nondegenerate (k:=k) (U h) fixed
    intro M mf
    have image : M∈Set.range U := by rw [pres.2.1]; exact ⟨fun _ ↦ mf,by simp⟩
    obtain ⟨x,rfl⟩ := image
    simp [←rep,zero,dot]
  simp only [pair,sum_char_dot ψ nt,hz,lnz,ite_false]

theorem hermitianFramePair_singleSpectrum (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (h : Vec k 9) :
    let q : ℂ := Fintype.card k
    determinantPairedFT ψ (hermitianFramePair U) (centered F Set.univ) h=
      if h=0 then -q^7+2*q^6-q^5+q^4-q^3 else if (U h).rank=1 then q^6-q^5+q^4-q^3
      else if (U h).rank=2 then q^4-q^3 else -q^3 := by
  obtain ⟨fixed,l,rep,pair⟩ := hermitianFramePair_frequency deg F U pres h
  have hz : U h=0 ↔ h=0 := ⟨fun eq ↦ pres.1 (eq.trans U.map_zero.symm),fun eq ↦ eq ▸ U.map_zero⟩
  have original : determinantPairedFT ψ (hermitianFramePair U) (centered F Set.univ) h=
      singleFT ψ (centered F Set.univ) l := by simp only [determinantPairedFT,singleFT,pair]
  simpa only [original,hz] using matrixPresentation_hermitianSingleByRank deg F U pres ψ l (U h) nt fixed rep

end DimensionGrowth
