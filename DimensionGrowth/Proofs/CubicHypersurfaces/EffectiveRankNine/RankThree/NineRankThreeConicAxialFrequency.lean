/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicAxialPhase
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointCrossRank
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import Mathlib.Tactic.ComputeDegree

/-! On a normal line, membership of the quadratic tangent frequency
in the tangent matrix image is either identically true or occurs at
most twice. In the former case each of its coefficients lifts. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

theorem quadricAxial_frequency {k : Type} [Field k] [NeZero (2:k)] {N : ℕ}
    (B : Fin N → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (σ : k) (v : Vec k N) (t u : Vec k 3) (a : k) :
    v+σ • quadricZeroCentreOutputs B (t+a • u)=(v+σ • quadricZeroCentreOutputs B t)+
      a • (σ • quadricAxialMixed B t u)+a^2 • (σ • quadricZeroCentreOutputs B u) := by
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,quadricZeroCentreOutputs,quadricAxialMixed,
    quadric_normalIncrement (bh i),mulVec_smul,smul_dotProduct,(bh i).eval_smul]
  ring

theorem quadricAxial_range_or_two {k : Type} [Field k] [Fintype k] [NeZero (2:k)] {N : ℕ}
    (M : Mat k N) (sym : M.IsSymm) (H W Z : Vec k N) :
    (H∈M.mulVecLin.range ∧ W∈M.mulVecLin.range ∧ Z∈M.mulVecLin.range) ∨
      (univ.filter fun a : k ↦ H+a • W+a^2 • Z∈M.mulVecLin.range).card≤2 := by
  let R := M.mulVecLin.range
  by_cases all : ∀ a : k,H+a • W+a^2 • Z∈R
  · left
    have h : H∈R := by simpa using all 0
    have p : H+W+Z∈R := by simpa using all 1
    have n : H-W+Z∈R := by simpa [sub_eq_add_neg] using all (-1)
    have sw : (2:k) • W∈R := by convert R.sub_mem p n using 1;rw [two_smul];abel
    have w : W∈R := by simpa [smul_smul,NeZero.ne (2:k)] using R.smul_mem (2:k)⁻¹ sw
    exact ⟨h,w,by convert R.sub_mem p (R.add_mem h w) using 1;abel⟩
  right
  push Not at all
  obtain ⟨a,miss⟩ := all
  have neg : ¬∀ b,M*ᵥb=0 → dot (H+a • W+a^2 • Z) b=0 :=
    fun test ↦ miss ((endpointQuadratic_compatibility_iff M sym _).mp test)
  push Not at neg
  obtain ⟨b,kb,ne⟩ := neg
  let P : Polynomial k := Polynomial.C (dot Z b)*Polynomial.X^2+Polynomial.C (dot W b)*Polynomial.X+Polynomial.C (dot H b)
  have read (s : k) : P.eval s=dot (H+s • W+s^2 • Z) b := by
    change _=(H+s • W+s^2 • Z) ⬝ᵥ b
    simp only [P,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
      show ∀ x : Vec k N,dot x b=x ⬝ᵥ b from fun _ ↦ rfl,add_dotProduct,smul_dotProduct,smul_eq_mul]
    ring
  have nonzero : P≠0 := fun eq ↦ ne ((read a).symm.trans (eq ▸ Polynomial.eval_zero))
  apply (Polynomial.card_le_degree_of_subset_roots (p:=P) (fun s hs ↦ (Polynomial.mem_roots nonzero).2 ?_)).trans
  · dsimp only [P];compute_degree
  · exact (read s).trans (((endpointQuadratic_compatibility_iff M sym _).mpr (mem_filter.mp hs).2) b kb)

end DimensionGrowth
