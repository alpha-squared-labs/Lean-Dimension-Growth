/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeScrollProjection
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeDirectrixProjection
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeRulingExtension
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.ScrollBaseChange
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.ScrollDirectrixFiveCoordinates
import all DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.CubicScrollBlocks
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AmbientSpanDegreeBound

/-! All branches of the inner-projection induction except the
five-coordinate Veronese extension are classified in their given frames. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- It suffices to recover the Veronese extension of the cubic scroll
with its directrix as projected tangent plane. -/
theorem minimalDegree_of_directrixVeronese
    (recover : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n d c v : ℕ) (S : Set (Vec k (n+1))),
      closedCone S → (vanishingIdeal k S).IsPrime → Submodule.span k S=⊤ → coneDegree S d (c+2) →
      d+c+1=n → ∀ p∈S,p≠0 → (∃ x∈S,∃ t : k,x+t • p∉S) →
      ∀ T : Vec k (n+1) →ₗ[k] Vec k n,Function.Surjective T → T.ker=k ∙ p →
      ∀ E : Vec k n ≃ₗ[k] (Vec k v × Vec k 5),
        let Z := zeroLocus k (vanishingIdeal k (T '' S))
        let W := (curveConeTangent (vanishingIdeal k S) p).map T
        (∀ (z : Vec k v) (A B C : k),E.symm (z,![A*B,A*C,B^2,B*C,C^2])∈Z) →
        (∀ y∈Z,(E y).2 2≠0 → ∃ A B C : k,(E y).2=![A*B,A*C,B^2,B*C,C^2]) →
        (∀ y∈W,(E y).2 2=0 ∧ (E y).2 4=0) → veroneseCone S) : Claim.minimalDegree := by
  apply minimalDegree_of_smoothScrollProjectionData
  intro k _ _ _ n d c S cl pr sp deg size dim high _ p on nz T onto ker Z W nv clZ prZ spZ degZ ruled rank sub _
  obtain ⟨r,a,L,repr⟩ := ruled
  have proj : Z=zeroLocus k (vanishingIdeal k (scrollParameters a L)) := repr
  have dimZ : affineDim Z=↑(d+1) := coneDimension_of_dimDegree _ (spanningCone_projectiveIdeal clZ prZ spZ (by omega)) degZ
  obtain ⟨count,cases⟩ := ScrollBlocks.maximalPlane_classification a L proj prZ spZ dimZ (by omega) W rank sub
  rcases cases with ⟨point,plane⟩ | ⟨direct,j,one,long,others,tangent,_⟩
  · obtain ⟨J,params,exceptional⟩ := ScrollBlocks.exists_infinityFrame a L point
    have image : Z=zeroLocus k (vanishingIdeal k (scrollParameters a J)) := by rw [params];exact proj
    obtain ⟨R,right⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
    let D := ScrollBlocks.RulingProjection.ofMinimalDegree cl pr sp deg size p on nv T R
      (fun y ↦ DFunLike.congr_fun right y) ker image (plane.trans exceptional.symm)
    have ds : affineDim S=↑(r+1) := by rw [count];exact coneDimension_of_dimDegree _ (spanningCone_projectiveIdeal cl pr sp (by omega)) deg
    have degree : 2≤∑ i,a i := by have := scrollAmbientRank a L;omega
    exact Or.inl (D.scroll_of_infinity cl.1 pr ds nz (image ▸ zeroLocus_vanishingIdeal_le _) degree)
  · let i := direct.pivot.1
    have two := ScrollBlocks.innerProjection_directrix_degree cl pr sp deg size p on nv T onto ker a L proj i j one long others tangent sub
    obtain ⟨v,E,params,openChart,ends⟩ := ScrollBlocks.directrix_fiveCoordinates a L i j one two others
    apply Or.inr
    apply recover k n d c v S cl pr sp deg size p on nz nv T onto ker E
    · intro z A B C
      change E.symm _∈Z
      rw [proj]
      exact zeroLocus_vanishingIdeal_le _ (params z A B C)
    · intro y hy off
      exact openChart y (proj ▸ hy) off
    · intro y hy
      apply ends
      change y∈W at hy
      rw [tangent] at hy
      exact hy

end DimensionGrowth
