/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeProjectedTangent
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeProjectionFibres
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Veronese.VeroneseLinearSpaces
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AmbientSpanDegreeBound
import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeCubics

/-! The remaining embedded Del Pezzo–Bertini classification is a single
lifting step from a scroll. The tangent space at the centre rules out a
Veronese cone as the image of the inner projection. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- It suffices to classify smooth extensions of rational normal scrolls
by one inner projection. The centre, projection and exceptional linear
space are all in the original embedding of the given cone. -/
theorem minimalDegree_of_smoothScrollProjectionData
    (lift : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (m d c : ℕ) (S : Set (Vec k (m+1))),
      closedCone S → (vanishingIdeal k S).IsPrime → Submodule.span k S=⊤ → coneDegree S d (c+2) →
      d+c+1=m → 2≤d → 2≤c → (∀ p∈S,p≠0 → finrank k (curveConeTangent (vanishingIdeal k S) p)=d+1) →
      ∀ p∈S,p≠0 → ∀ T : Vec k (m+1) →ₗ[k] Vec k m,Function.Surjective T → T.ker=k ∙ p →
        let Z := zeroLocus k (vanishingIdeal k (T '' S))
        let W := (curveConeTangent (vanishingIdeal k S) p).map T
        (∃ x∈S,∃ t : k,x+t • p∉S) → closedCone Z → (vanishingIdeal k Z).IsPrime → Submodule.span k Z=⊤ →
        coneDegree Z d (c+1) → scroll Z → finrank k W=d → (W : Set (Vec k m))⊆Z →
        (∀ y∈Z,(y∉W → ∃! x,x∈S ∧ T x=y) ∧ (y∈W → ∀ x∈S,T x=y → ∀ a : k,x+a • p∈S)) →
          scroll S ∨ veroneseCone S) : Claim.minimalDegree := by
  apply minimalDegree_of_higherDegreeClassification
  intro k _ _ _ n d δ S closed prime span degree ambient dim high
  induction δ using Nat.strong_induction_on generalizing n d with
  | ind δ ih =>
    apply minimalDegree_fixedDegree_of_vertexFreeClassification high _ S closed prime span degree ambient dim
    clear n d S closed prime span degree ambient dim
    intro n d S cl pr sp deg size dim vertexFree
    obtain ⟨c,rfl⟩ : ∃ c,δ=c+2 := ⟨δ-2,by omega⟩
    obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
    have nonvertex (p : Vec k (m+1)) (nz : p≠0) : ∃ x∈S,∃ a : k,x+a • p∉S := by
      by_contra! moves
      exact nz (vertexFree p (fun a x hx ↦ moves x hx a))
    have smooth (p) (hp : p∈S) (nz : p≠0) := minimalDegree_nonvertex_tangent cl pr sp deg
      (by omega) (by omega) hp (nonvertex p nz)
    obtain ⟨i,coord⟩ := (spanningCone_projectiveIdeal cl pr sp (by omega)).2.2
    obtain ⟨p,on,nz⟩ : ∃ p∈S,p≠0 := by
      by_contra! zero
      exact coord (fun x hx ↦ by rw [zero x hx];simp)
    obtain ⟨T,onto,ker,clZ,prZ,spZ,degZ,rank,sub⟩ :=
      minimalDegree_projectFrom_tangent cl pr sp deg (by omega) p on (nonvertex p nz)
    let Z := zeroLocus k (vanishingIdeal k (T '' S))
    have classified : scroll Z ∨ veroneseCone Z := by
      by_cases cubic : c+1=3
      · obtain rfl : m=d+3 := by omega
        have cubicDegree : coneDegree Z d 3 := by simpa only [cubic] using degZ
        exact Or.inl (minimalDegree_cubic_scroll clZ prZ spZ cubicDegree)
      exact ih (c+1) (by omega) m d Z clZ prZ spZ degZ (by omega) dim (by omega)
    refine lift k m d c S cl pr sp deg (by omega) dim (by omega) smooth p on nz T onto ker (nonvertex p nz) clZ prZ spZ degZ ?_ rank sub ?_
    · refine classified.resolve_right fun ver ↦ ?_
      have krull : affineDim Z=↑(d+1) := coneDimension_of_dimDegree _ (spanningCone_projectiveIdeal clZ prZ spZ (by omega)) degZ
      have bound := veroneseCone_linearSpace ver krull _ sub
      omega
    · exact fun y hy ↦ minimalDegree_innerProjection_fibre_at cl pr sp deg (by omega) p on
        (nonvertex p nz) T onto ker y hy

/-- The fibre and projected tangent description suffice for the smooth lifting step. -/
theorem minimalDegree_of_smoothScrollProjections
    (lift : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (m d c : ℕ) (S : Set (Vec k (m+1))),
      closedCone S → (vanishingIdeal k S).IsPrime → Submodule.span k S=⊤ → coneDegree S d (c+2) →
      d+c+1=m → 2≤d → 2≤c → (∀ p∈S,p≠0 → finrank k (curveConeTangent (vanishingIdeal k S) p)=d+1) →
      ∀ p∈S,p≠0 → ∀ T : Vec k (m+1) →ₗ[k] Vec k m,Function.Surjective T → T.ker=k ∙ p →
        let Z := zeroLocus k (vanishingIdeal k (T '' S))
        let W := (curveConeTangent (vanishingIdeal k S) p).map T
        coneDegree Z d (c+1) → scroll Z → finrank k W=d → (W : Set (Vec k m))⊆Z →
        (∀ y∈Z,(y∉W → ∃! x,x∈S ∧ T x=y) ∧ (y∈W → ∀ x∈S,T x=y → ∀ a : k,x+a • p∈S)) →
          scroll S ∨ veroneseCone S) : Claim.minimalDegree := by
  apply minimalDegree_of_smoothScrollProjectionData
  intro k _ _ _ m d c S cl pr sp deg size dim high smooth p on nz T onto ker Z W _ _ _ _ degZ ruled rank sub fibres
  exact lift k m d c S cl pr sp deg size dim high smooth p on nz T onto ker degZ ruled rank sub fibres

end DimensionGrowth
