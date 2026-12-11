/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicSilentSlope
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicUnfactored
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeContractedSupport
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularPhysicalPairs
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalPairBound
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables

/-! The nonconstant binary flat test gives the original regular rows.
Off its zero set all pairs are small; on it a fixed radical polar is free. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open Pencil

theorem nineRankThree_conicSilent_regularRows (projection : Claim.projectScalarStrata) :
    ∃ (A : ℝ) (b p : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p<ringChar k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (M : Mat k 6),M.IsSymm → M.rank=3 →
      ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
      ∀ (V : QuadricConicFrame M B) (c : Poly k 3),c.IsHomogeneous 3 →
      (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun z ↦ eval z c) x t) →
      V.axis 0=0 → quadricZeroCentreOutputs B V.axis=0 → ∀ J : Vec k 6 →ₗ[k] Vec k 6,
      (∀ b∈M.mulVecLin.range,M*ᵥJ b=b) → (∃ r,¬V.flatSlope c J r) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ P : Vec k 18 → Prop,
      (∀ z,P z → V.freeSweep (front (n:=3) (back (m:=9) z)) (back (m:=6) (front (n:=9) z)) ∧
        Fin.tail (V.coordinates (back (m:=6) (front (n:=9) z)))≠0) →
      fitsFifth (fun z : Vec k (9+9) ↦ if P z then quadricRegularCentreScalarPiece F {t : Vec k 3 | t 0≠0} ψ
        (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z))
        (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z)) else 0) A b := by
  obtain ⟨C,j,p₁,Cp,free⟩ := nineRankThree_freeTest_rows projection
  obtain ⟨D,b,p₂,Dp,small⟩ := nineRegular_selectedPhysicalRows projection 12 (by norm_num)
  refine ⟨C+D,j+b,max (max p₁ p₂) 4,add_nonneg Cp Dp,?_⟩
  intro k _ _ _ _ char F hom M sym rk B bh ess V c ch model marked silent J inv nonflat ψ nt P picked
  obtain ⟨d,active,kill⟩ := quadricConic_nonflatTest V c J nonflat
  let bdir (z : Vec k 18) := Fin.tail (V.coordinates (back (m:=6) (front (n:=9) z)))
  let E (z : Vec k 18) := d ⬝ᵥ RegularRadical.veronese (bdir z)=0
  let W (z : Vec k 18) := quadricRegularCentreScalarPiece F {t : Vec k 3 | t 0≠0} ψ
    (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z))
    (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z))
  let good (z : Vec k 18) := P z ∧ E z
  let bad (z : Vec k 18) := P z ∧ ¬E z
  have left := free k ((le_max_left p₁ p₂).trans_lt ((le_max_left ..).trans_lt char)) F hom M sym rk B bh ess
    (fun L lh _ ↦ V.unfactored L lh) (fun z ↦ eval z c) model (V.testAxis d) (V.testAxis_ne d active) ψ nt good (fun z g ↦
      V.testAxis_free d _ _ (picked z g.1).1 (picked z g.1).2 g.2)
  let T (z : Vec k 18) (s : Vec k 2) := if bad z then quadricPhysicalPair F ψ (front (n:=9) z) (back (m:=9) z) s else 0
  have select (z s) : T z s=0 ∨ T z s=quadricPhysicalPair F ψ (front (n:=9) z) (back (m:=9) z) s := by
    by_cases h : bad z <;> simp [T,h]
  have size (z s) : ‖T z s‖≤12*residueSize k^(5:ℝ) := by
    by_cases yes : bad z
    swap
    · rw [show T z s=0 from ite_eq_right yes,norm_zero];exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [show T z s=_ from ite_eq_left yes]
    by_contra! high
    exact yes.2 (kill _ (nineRankThree_conicSilentSlope ((le_max_right ..).trans_lt char) F hom sym rk bh V c ch model marked silent J inv _ _ s
      (picked z yes.1).1 (picked z yes.1).2 ψ nt high))
  have right := small k ((le_max_right p₁ p₂).trans_lt ((le_max_left ..).trans_lt char)) F hom ψ nt T select size
  have mean (z : Vec k 18) : scalarPlaneAverage (T z)=if bad z then W z else 0 := by
    by_cases yes : bad z
    · simpa only [T,yes,ite_true,W] using quadricPhysical_regularAverage F ψ (front (n:=9) z) (back (m:=9) z)
    · simp [T,yes,scalarPlaneAverage]
  apply (fitsFifth_add Cp Dp left right).of_norm_le
  intro z
  rw [mean]
  by_cases pz : P z <;> by_cases ez : E z <;> simp [good,bad,pz,ez,W]

end DimensionGrowth
