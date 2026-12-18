/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
public import DimensionGrowth.Sharp.QuarticTests
import Mathlib.Tactic

/-! Sum the actual lines selected on each integral section. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpPlane
open SharpQuartic SharpCaps


set_option maxHeartbeats 1300000 in
theorem pay (K : Type) [Field K] [NumberField K] (r g : ℕ) (hr : 6 ≤ r) (A L : ℝ)
    (hA : 1 ≤ A) (hL : 0 < L) :
    ∃ C > (0:ℝ), ∀ F : Poly K (r+1), geoForm 4 F → lineTest F g → conicTest F g L →
      ∀ B ≥ (2:ℝ), coeffHeight F ≤ B → ∀ S ⊆ atHeight (hypersurface F) B,
      (∀ p ∈ S, ∀ U ∈ onLines F, p ∈ linearPoints U → B^(1-1/(r:ℝ)) < planeHeight U) →
      (∀ p ∈ S, ∃ W : Submodule K (Vec K (r+1)), finrank K W = 4 ∧ p ∈ linearPoints W ∧
        ¬ SharpPencil.bad F 4 W ∧ planeHeight W ≤ A*B^(sectionPower r)) →
      CardBound S (C*B^((r:ℝ)-1)) := by
  obtain ⟨η,a,he,ha,weights⟩ := Result.quarticFrameSum K r g hr A hA
  obtain ⟨P,s,hP,hs,frame⟩ := Result.quarticFrameTransfer K (r+1) η A a L he hA ha hL
  obtain ⟨W,hW,sum⟩ := weights s hs
  obtain ⟨Y,hY,lines⟩ := Result.quarticLongLines K r g A hA
  obtain ⟨_,_,spaces⟩ := Result.sharpFrameCount K (r+1) 4
  let X := A^((r:ℝ)+1)
  let Z := A^((r:ℝ)+1/2)
  refine ⟨P*W+Y*(P*W+X+Z),by dsimp only [X,Z]; positivity,?_⟩
  rintro F geo ⟨V,vc,vd,regular⟩ ⟨V',vc',vd',ordinary⟩ B big low S sub away cover
  have hb : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le hb
  let D := B^(1-1/(r:ℝ))
  let R := A*B^(sectionPower r)
  obtain ⟨hd,db,hr',rb,hx,hz⟩ := longScale r A B (by exact_mod_cast hr) hA hb
  let Uset := {U : Submodule K (Vec K (r+1)) |
    finrank K U = 4 ∧ planeHeight U ≤ R ∧ ¬ SharpPencil.bad F 4 U}
  have finite : Uset.Finite := (spaces R hr').1.subset (fun _ h ↦ ⟨h.1,h.2.1⟩)
  let T := finite.toFinset
  have mem (U) (h : U ∈ T) : U ∈ Uset := finite.mem_toFinset.mp h
  let exc := atypical F L
  have typical (U) (h : exc U = false) : ∀ b : Basis (Fin 4) K U,
      SharpConic.familyBound (linearPullback (frameEmbedding b) F) (1/2) L := by
    simpa [exc,atypical] using h
  let weight U := B^(3*η)*price (s*(B/relMinimum U 1)) (fibreHeight F U a) (exc U)
  have per (U) (h : U ∈ T) : ∃ I : Finset (Submodule K (Vec K (r+1))),
      (∀ V ∈ I, V ∈ onLines F ∧ V ≤ U) ∧
      (I.card:ℝ) ≤ P*weight U ∧ CardBound (off S U I) (P*weight U) := by
    obtain ⟨rank,height,good⟩ := mem U h
    unfold weight
    rw [←mul_assoc]
    exact frame F geo B big S sub U rank (height.trans rb) good (exc U) (typical U)
  choose! I data using per
  have total : ∑ U ∈ T, weight U ≤ W*B^((r:ℝ)-1) := by
    refine sum F geo B big low T (fun U h ↦ ⟨(mem U h).1,(mem U h).2.1⟩) exc V' vc' vd' ?_
    intro z li U h fail
    by_contra outside
    have norm : ∀ b : Basis (Fin 4) K U, SharpConic.familyBound
        (linearPullback (frameEmbedding b) F) (1/2) L := ordinary z li outside (mem U h).2.2
    exact (show ¬∀ b : Basis (Fin 4) K U, SharpConic.familyBound
        (linearPullback (frameEmbedding b) F) (1/2) L from of_decide_eq_true fail) norm
  let d := (r:ℝ)-1
  have budget : ∑ U ∈ T, P*weight U ≤ P*W*B^d := by
    rw [←Finset.mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left total hP.le
  have outside := (sumCover T (fun U ↦ off S U (I U)) (fun U ↦ P*weight U)
    (fun U h ↦ (data U h).2.2)).weaken budget
  have long := lines F geo B R D big hr' rb hd db S sub away T I
    (fun U h ↦ ⟨(mem U h).1,(mem U h).2.1,(mem U h).2.2,(data U h).1⟩) V vc vd
    (fun z li h ↦ regular z li (mem _ h).2.2 _ (data _ h).1)
  have count : ∑ U ∈ T, ((I U).card:ℝ) ≤ P*W*B^d :=
    (Finset.sum_le_sum (fun U h ↦ (data U h).2.1)).trans budget
  have pro : B^2/D*R^(r+1) ≤ X*B^d := by
    rw [←Real.rpow_natCast R]
    push_cast
    exact hx
  have billed := long.weaken (mul_le_mul_of_nonneg_left (add_le_add (add_le_add count pro) hz) hY.le)
  refine ((outside.union billed).subset ?_).weaken (le_of_eq ?_)
  · intro p hp
    obtain ⟨U,rk,inU,good,small⟩ := cover p hp
    have h : U ∈ T := finite.mem_toFinset.mpr ⟨rk,small,good⟩
    by_cases hit : ∃ V ∈ I U, p ∈ linearPoints V
    · exact Or.inr ⟨U,h,hp,hit⟩
    · exact Or.inl ⟨U,h,hp,inU,fun V hv le ↦ hit ⟨V,hv,le⟩⟩
  · dsimp only [X,Z,d]; ring

end DimensionGrowth.SharpPlane
