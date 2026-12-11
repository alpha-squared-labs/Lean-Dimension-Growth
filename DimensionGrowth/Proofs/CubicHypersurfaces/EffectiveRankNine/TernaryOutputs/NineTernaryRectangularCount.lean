/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.TernaryOutputs.NineTernaryRegularBox
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! Return the ternary-coordinate estimate to the actual rectangular
quotient and exhibit the quadratic section in the same coordinates. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

theorem nineTernary_rectangularCount {K : Type} [Field K] [NumberField K]
    (σ : Equiv.Perm (Fin 9)) (G : Poly K 9) (P : Poly K 3) (S : Vec ℝ 9) (U V W R : ℝ)
    (light : ∀ j : Fin 3,S (σ (j.castAdd 6))≤U)
    (mid : ∀ j : Fin 2,S (σ ((Fin.natAdd 3 j).castAdd 4))≤V)
    (high : ∀ j : Fin 4,S (σ (Fin.natAdd 5 j))≤W)
    (count : CardBound {z : Vec K 3 × Vec K 2 × Vec K 4 | z.1∈integralBox K 3 U ∧ z.2.1∈integralBox K 2 V ∧
      z.2.2∈integralBox K 4 W ∧ eval (nineTernaryCoordinates σ z.1 z.2.1 z.2.2) G=0 ∧ eval z.1 P≠0} R) :
    CardBound {y∈rectBox S | eval y G=0 ∧ eval y (rename (fun j : Fin 3 ↦ σ (j.castAdd 6)) P)≠0} R := by
  let put (z : Vec K 3 × Vec K 2 × Vec K 4) := nineTernaryCoordinates σ z.1 z.2.1 z.2.2
  let X := {z : Vec K 3 × Vec K 2 × Vec K 4 | z.1∈integralBox K 3 U ∧ z.2.1∈integralBox K 2 V ∧
      z.2.2∈integralBox K 4 W ∧ eval (put z) G=0 ∧ eval z.1 P≠0}
  have img : CardBound (put '' X) R := ⟨count.1.image put,(Nat.cast_le.mpr (Set.ncard_image_le count.1)).trans count.2⟩
  apply img.subset
  rintro y ⟨side,on,off⟩
  let s (i : Fin 3) := y (σ (i.castAdd 6))
  let v (i : Fin 2) := y (σ ((Fin.natAdd 3 i).castAdd 4))
  let h (i : Fin 4) := y (σ (Fin.natAdd 5 i))
  have eq : put (s,v,h)=y := by
    funext j
    obtain ⟨i,rfl⟩ := σ.surjective j
    cases i using Fin.addCases (m:=5) (n:=4) with
    | right i => simp [put,nineTernaryCoordinates,h]
    | left i =>
      cases i using Fin.addCases (m:=3) (n:=2) with
      | left i => simp [put,nineTernaryCoordinates,s]; rfl
      | right i => simp [put,nineTernaryCoordinates,v]
  have coords (n : ℕ) (r : Fin n → Fin 9) (b : ℝ) (cap : ∀ j,S (r j)≤b) :
      (fun j ↦ y (r j))∈integralBox K n b :=
    ⟨fun j ↦ (side _).1,fun j u ↦ ((side _).2 u).trans (cap j)⟩
  exact ⟨(s,v,h),⟨coords _ _ _ light,coords _ _ _ mid,coords _ _ _ high,eq ▸ on,by
    rw [eval_rename] at off; exact off⟩,eq⟩

end DimensionGrowth
