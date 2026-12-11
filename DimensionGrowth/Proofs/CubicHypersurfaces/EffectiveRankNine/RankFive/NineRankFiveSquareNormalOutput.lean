/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquarePlaneKernel
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreLinearShift
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveProductLevel

/-! Dehomogenization at the first normal coordinate separates the linear
and binary quadratic terms in a rank-five square radical polar. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.NineSquarePlane
variable {k : Type} [Field k] [NeZero (2:k)]

theorem dehomogenized (M : Mat k 6) (sym : M.IsSymm) (rank : M.rank=5)
    (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (a : M.mulVecLin.ker) (na : a≠0)
    (γ : k) (radical : ∀ t : Vec k 3,a.val ⬝ᵥ quadricZeroCentreOutputs B t=γ*(t 0)^2) :
    ∃ (f : Vec k 6) (L : Vec k 2 →ₗ[k] Vec k 6),
      a.val ⬝ᵥ f=γ ∧ (∀ z,a.val ⬝ᵥ L z=0) ∧ (∀ z,a.val ⬝ᵥ binaryValues (quadricZeroCentreRestriction B) z=0) ∧
      (∀ z,quadricZeroCentreOutputs B (Fin.cons 1 z)=f+(L z+binaryValues (quadricZeroCentreRestriction B) z)) ∧
      ∀ z,L z+binaryValues (quadricZeroCentreRestriction B) z∈M.mulVecLin.range := by
  obtain ⟨T,read⟩ := quadricZeroCentre_ternaryOutput_split B bh
  let e : Vec k 3 := Fin.cons 1 0
  let f := T e
  let L := T.comp flagTailLift
  let q := binaryValues (quadricZeroCentreRestriction B)
  have decomp (z : Vec k 2) : Fin.cons (1:k) z=e+flagTailLift z := by
    funext i
    cases i using Fin.cases <;> simp [e,flagTailLift]
  have bval (z : Vec k 2) : quadricZeroCentreOutputs B (Fin.cons 1 z)=f+(L z+q z) := by
    rw [read]
    change q z+(1:k) • T (Fin.cons 1 z)=_
    rw [one_smul,decomp,map_add]
    change q z+(f+L z)=_
    abel
  have aq (z : Vec k 2) : a.val ⬝ᵥ q z=0 := by
    have eq := radical (Fin.cons 0 z)
    rw [read] at eq
    change a.val ⬝ᵥ (fun i ↦ eval z (quadricZeroCentreRestriction B i))=0
    simpa only [Fin.tail_cons,Fin.cons_zero,zero_smul,add_zero,zero_pow (by decide : 2≠0),mul_zero] using eq
  have val (z : Vec k 2) : a.val ⬝ᵥ f+a.val ⬝ᵥ L z=γ := by
    have eq := radical (Fin.cons 1 z)
    rw [bval,dotProduct_add,dotProduct_add,aq,add_zero] at eq
    simpa using eq
  have af : a.val ⬝ᵥ f=γ := by simpa using val 0
  have al z : a.val ⬝ᵥ L z=0 := by have h := val z;rw [af] at h;exact add_eq_left.mp h
  exact ⟨f,L,af,al,aq,bval,fun z ↦ (quadricRankFive_image_iff_radical M sym rank a na _).mpr
    (by rw [dotProduct_add,al,aq,add_zero])⟩

end DimensionGrowth.NineSquarePlane
