/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ReadConic
public import DimensionGrowth.Sharp.ConicFamilySum
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {K : Type} [Field K] [NumberField K] {n r δ d : ℕ}

theorem twoCosts {α : Type*} {S T : Set α} {a b : ℝ} (f : CardBound S a)
    (g : CardBound T b) : CardBound (S ∪ T) (a+b) := by
  refine ⟨f.1.union g.1,?_⟩
  have h : ((S ∪ T).ncard : ℝ) ≤ S.ncard + (T.ncard:ℝ) := by exact_mod_cast Set.ncard_union_le S T
  exact h.trans (add_le_add f.2 g.2)

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.sharpChowFamily : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ L > (0:ℝ), ∀ F : Poly K 4, geoForm 4 F →
    conicWitness (geometric F) ⊤ → SharpConic.familyBound F (1/2) L

theorem Result.sharpChowFamily : Claim.sharpChowFamily := by
  intro K _ _
  obtain ⟨r,⟨e⟩⟩ := indexGrid
  obtain ⟨A,one,lift⟩ := Result.sharpChowLift K
  obtain ⟨C,pos,count⟩ := Result.sharpChowParameters K e
  let M : ℝ := ↑(4*pairCap)
  have nn : 0 ≤ M := Nat.cast_nonneg _
  have ap : 0 < A := by linarith
  refine ⟨M+C*(2*A)^((1:ℝ)/2),by positivity,?_⟩
  intro F geo wit R lo
  have rp : 0 < R := by linarith
  have hom : (geometric F).IsHomogeneous 4 := geo.1.map _
  obtain ⟨P,sp⟩ := Result.sharpConicFibres hom geo.2 wit
  let E := familyCut (geometric F) P
  let S := atHeight (validParams K (geometric F) P e) (2*A*R)
  have ce : CardBound E M := ⟨sp.exc,Nat.cast_le.mpr sp.count⟩
  have cs := count hom geo.2 wit sp (2*A*R) (by nlinarith)
  have image : CardBound (readConic e '' S) (C*(2*A*R)^((1:ℝ)/2)) :=
    ⟨cs.1.image _,(Nat.cast_le.mpr (Set.ncard_image_le cs.1)).trans cs.2⟩
  refine (boundSub ?_ (twoCosts ce image)).weaken ?_
  · rintro V ⟨smooth,on,Ψ,chow,ht⟩
    obtain ⟨b,D,rfl,a,na,eq⟩ := lift e smooth chow
    by_cases outside : D.pts ∈ E
    · exact Or.inl outside
    obtain ⟨p,h,rep⟩ := pointOfSignal na eq
    refine Or.inr ⟨p,⟨inParams rep on outside,?_⟩,readOfRep rep⟩
    rw [h]
    exact b.trans ((mul_le_mul_of_nonneg_left ht ap.le).trans (by nlinarith))
  rw [Real.mul_rpow (by positivity : 0 ≤ 2*A) rp.le,add_mul,←mul_assoc]
  exact add_le_add_left (le_mul_of_one_le_right nn (Real.one_le_rpow lo (by norm_num))) _

end DimensionGrowth
