/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankThreeLifts
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Veronese.TernaryVeroneseScalarBound

/-! Elementary cancellation for five ternary quadrics whose projection
centre is invertible. Any five-output scalar sum is the sum of at most
three complete Veronese frequency slices. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- Over the actual field of summation, a full-rank centre gives a
uniform O(q) estimate off the two cubic and pairing coefficients.
Both zero endpoints are allowed. -/
theorem fiveTernary_rankThree_scalarBound :
    ∃ C : ℝ,0<C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] (H : NormalForms k 3 5),
      ternaryFullRankCentre H → ∀ (ψ : AddChar k ℂ),ψ≠1 →
      ∀ (c : Vec k 5) (p : Vec k 3) (v : Vec k 5) (w : Vec k 3),
      dot c (H.mapValue p)+eval p H.residual≠0 ∨ dot c v+dot w p≠0 →
      ‖ternaryScalarFibreSum ψ H.mapValue H.residual c p v w‖≤C*residueSize k := by
  obtain ⟨A,apos,six⟩ := sixTernary_completeFibre_bound
  refine ⟨3*A,by positivity,?_⟩
  intro k _ _ _ H ⟨L,c₀,onto,ker,values,rank⟩ ψ nt c p v w off
  obtain ⟨E,card,read,split⟩ := fiveTernary_rankThree_splitSum H L c₀ onto ker values rank v
  let P := (dotProductEquiv k (Fin 5) c).comp L
  let c' := (dotProductEquiv k (Fin 6)).symm P
  have paired (y) : dot c' y=dot c (L y) :=
    congrArg (fun t : Module.Dual k (Vec k 6) ↦ t y) ((dotProductEquiv k (Fin 6)).apply_symm_apply P)
  let g (b r : k) (x : Vec k 3) : ℂ := if b*r*(b+r)≠0 then
    ψ (b*eval x H.residual+r*(dot c (H.mapValue (x+p))+eval (x+p) H.residual)+dot w x) else 0
  have flip (a b : Prop) [Decidable a] [Decidable b] (s : ℂ) :
       (if a ∧ b then s else 0)=(if b then if a then s else 0 else 0) := by
    by_cases ha:a <;> by_cases hb:b <;> simp [ha,hb]
  have eq : ternaryScalarFibreSum ψ H.mapValue H.residual c p v w=
      ∑ y∈E,ternaryScalarFibreSum ψ sixTernarySquare H.residual c' p y w := by
    simpa only [ternaryScalarFibreSum,flip,paired,values,g] using split p g
  rw [eq]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _y∈E,A*residueSize k := Finset.sum_le_sum (fun y hy ↦
      six k H.residual H.cubic ψ nt c' p y w (by simpa only [paired,values,read y hy] using off))
    _ = (E.card:ℝ)*(A*residueSize k) := by simp [nsmul_eq_mul]
    _ ≤ 3*(A*residueSize k) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card)
      (mul_nonneg apos.le (Nat.cast_nonneg _))
    _ = _ := by ring

end DimensionGrowth
