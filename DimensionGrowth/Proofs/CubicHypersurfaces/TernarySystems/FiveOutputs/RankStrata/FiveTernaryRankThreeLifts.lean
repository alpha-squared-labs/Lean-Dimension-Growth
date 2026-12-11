/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryProjectionCentre
import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetLevelSixLine
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitZeroSpectrum

/-! Frequency lifts from five to six ternary quadrics. A sum of two
scalar multiples of Veronese squares has matrix rank at most two.
A full-rank projection centre cuts the determinantal cubic properly
on every affine fibre, including fibres over a non-prime field. -/

public noncomputable section
open Matrix Module
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- The projection of the Veronese square has an invertible centre
matrix, in the displayed field and the original output coordinates. -/
@[expose] def ternaryFullRankCentre (M : NormalForms k 3 5) : Prop :=
  ∃ (L : Vec k 6 →ₗ[k] Vec k 5) (c : Vec k 6), Function.Surjective L ∧ L.ker=k ∙ c ∧
    (∀ x,L (sixTernarySquare x)=M.mapValue x) ∧ (sixTernarySymmetric c).rank=3

/-- Independently of the two endpoints and of the phase, at most three
six-coordinate frequencies can lift a specified five-coordinate frequency. -/
theorem fiveTernary_rankThree_lifts [Fintype k] (L : Vec k 6 →ₗ[k] Vec k 5) (c : Vec k 6)
    (onto : Function.Surjective L) (ker : L.ker=k ∙ c) (rank : (sixTernarySymmetric c).rank=3)
    (v : Vec k 5) :
    ∃ E : Finset (Vec k 6), E.card≤3 ∧ (∀ y∈E,L y=v) ∧
      ∀ (p : Vec k 3) (b r : k) (x : Vec k 3),
      let z := -(b • sixTernarySquare x+r • sixTernarySquare (x+p))
      L z=v → z∈E := by
  classical
  obtain ⟨u,hu⟩ := onto v
  let U := sixTernarySymmetric u
  let C := sixTernarySymmetric c
  let low := Finset.univ.filter (fun s : k ↦ (U+s • C).rank<3)
  let lift (s : k) := u+s • c
  have hc : L c=0 := (show c∈L.ker from ker ▸ Submodule.mem_span_singleton_self c)
  refine ⟨low.image lift,Finset.card_image_le.trans (determinantCoset_lowRankLine U C rank.ge),?_,?_⟩
  · intro y hy
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hy
    simp [lift,hu,hc]
  · intro p b r x z eq
    have diff : z-u∈k ∙ c := ker ▸ (show z-u∈L.ker by rw [LinearMap.mem_ker,map_sub,eq,hu,sub_self])
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp diff
    have liftEq : lift s=z := by dsimp only [lift];rw [hs];abel
    apply Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,liftEq⟩
    have eqM : U+s • C=sixTernarySymmetric z := by
      rw [←liftEq];simp only [lift,map_add,map_smul,U,C]
    rw [eqM,←determinantSplit_singularRank]
    change (sixTernarySymmetric (-(b • sixTernarySquare x+r • sixTernarySquare (x+p)))).det=0
    rw [map_neg,map_add,map_smul,map_smul,sixTernarySymmetric_square,sixTernarySymmetric_square]
    set y := x+p
    have entry (i j : Fin 3) : (-(b • vecMulVec x x+r • vecMulVec y y)) i j=
        -(b*(x i*x j)+r*(y i*y j)) := rfl
    simp only [det_fin_three,entry]
    ring

/-- Exact finite-sum disintegration. The sign convention is that the
unlifted endpoint sum is the negative of the covector v. Any scalar
and endpoint masks can be included in the arbitrary complex weight. -/
theorem fiveTernary_rankThree_splitSum [Fintype k] (M : NormalForms k 3 5) (L : Vec k 6 →ₗ[k] Vec k 5)
    (c : Vec k 6) (onto : Function.Surjective L) (ker : L.ker=k ∙ c)
    (values : ∀ x,L (sixTernarySquare x)=M.mapValue x) (rank : (sixTernarySymmetric c).rank=3)
    (v : Vec k 5) :
    ∃ E : Finset (Vec k 6), E.card≤3 ∧ (∀ y∈E,L y=v) ∧ ∀ (p : Vec k 3) (g : k → k → Vec k 3 → ℂ),
      (∑ b : k,∑ r : k,∑ x : Vec k 3,if b • M.mapValue x+r • M.mapValue (x+p)= -v then g b r x else 0)=
        ∑ y∈E,∑ b : k,∑ r : k,∑ x : Vec k 3,if b • sixTernarySquare x+r • sixTernarySquare (x+p)= -y
          then g b r x else 0 := by
  classical
  obtain ⟨E,card,project,incl⟩ := fiveTernary_rankThree_lifts L c onto ker rank v
  refine ⟨E,card,project,?_⟩
  intro p g
  have point (b r : k) (x : Vec k 3) :
      (if b • M.mapValue x+r • M.mapValue (x+p)= -v then g b r x else 0)=
        ∑ y∈E,if b • sixTernarySquare x+r • sixTernarySquare (x+p)= -y then g b r x else 0 := by
    let z := -(b • sixTernarySquare x+r • sixTernarySquare (x+p))
    have projected : L z= -(b • M.mapValue x+r • M.mapValue (x+p)) := by simp [z,values]
    have projectedEq : b • M.mapValue x+r • M.mapValue (x+p)= -v ↔ L z=v := by rw [projected,neg_eq_iff_eq_neg]
    have liftedEq (y : Vec k 6) : b • sixTernarySquare x+r • sixTernarySquare (x+p)= -y ↔ z=y := neg_eq_iff_eq_neg.symm
    simp only [projectedEq,liftedEq,Finset.sum_ite_eq]
    by_cases h : L z=v
    · have hz : z∈E := incl p b r x h
      rw [ite_eq_left h,ite_eq_left hz]
    · have hz : z∉E := fun hy ↦ h (project z hy)
      rw [ite_eq_right h,ite_eq_right hz]
  simp_rw [point]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2;intro b
    rw [Finset.sum_comm]
    arg 2;intro r
    rw [Finset.sum_comm]

end DimensionGrowth
