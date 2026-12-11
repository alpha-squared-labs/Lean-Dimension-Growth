/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Ramification.FourierUnramifiedPunctures
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierArtinSchreierCurve
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleLisseSpecialization
import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactBoundaryPullback
import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCompactDegreeZero

/-! Removing finite points from the affine line with a nontrivial
coordinate character. The resulting first compact rank is the number
of removed affine points. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open scoped Classical
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleBaseChange ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {U W X : Scheme.{0}} (u : U ⟶ W) [IsOpenImmersion u] (v : W ⟶ X) [IsOpenImmersion v]
    {K S I : Type} [Field K] [IsAlgClosed K] [Field S] [Finite S] [Fintype I]
    (p : I → (Spec (.of K) ⟶ X)) [∀ i, IsClosedImmersion (p i)]
    (distinct : Function.Injective fun i ↦ p i default)
    (boundary : ∀ x : X, x ∉ Set.range (u ≫ v) ↔ ∃ i, p i default = x)

include distinct boundary in
/-- If a lisse line has vanishing compact cohomology in degrees zero and
one, every puncture removed in its interior contributes exactly one to
the first compact rank. -/
theorem puncturedLine_firstRank (L : Sheaf W.smallEtaleTopology (ModuleCat.{0} S))
    (line : L.IsLocallyConstantIn W.smallEtaleTopology (fun E ↦ Nonempty (E ≅ ModuleCat.of S S)))
    (zero : Subsingleton (compactCohomology v L 0)) (one : Subsingleton (compactCohomology v L 1)) :
    finrank S ((fourierCompactModuleFunctor (u ≫ v) S 1).obj ((arithmeticPullback u (ModuleCat.{0} S)).obj L)) =
      (Finset.univ.filter (fun i ↦ p i default ∈ Set.range v)).card := by
  have finite : Finite (compactCohomology v L 1) := Finite.of_subsingleton
  have : Subsingleton ((fourierCompactModuleFunctor v S 1).obj L) := one
  have trivial : finrank S ((fourierCompactModuleFunctor v S 1).obj L) = 0 :=
    finrank_zero_of_subsingleton
  simpa only [finrank_self,trivial,mul_one,add_zero] using
    unramifiedPunctures_firstRank u v p distinct boundary L (ModuleCat.of S S) line zero finite

section Character
variable (K k : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)] [Field k] [Fintype k] [Algebra k K]
    {S : Type} [Field S] [Finite S] [CharP S 2]
local notation "A₀" => Localization.Away (1 : Polynomial K)
local notation "t₀" => algebraMap (Polynomial K) (A₀) Polynomial.X
local instance : IsDomain (A₀) := Localization.Away.isDomain one_ne_zero
local notation "v₀" => (parameterCompactification K (1 : Polynomial K)).j
local notation "F₀" ψ:arg => characterSheaf (t₀) (finiteEtale_fibre k (A₀) (t₀)).1 ψ

/-- Finite punctures in the original affine coordinate character. The
identity follows from the compact vanishing of the full character line. -/
theorem puncturedAffineCharacter_firstRank {U : Scheme.{0}} (u : U ⟶ Spec (.of (A₀))) [IsOpenImmersion u]
    {I : Type} [Fintype I] (p : I → (Spec (.of K) ⟶ binaryProjectiveLine K)) [∀ i, IsClosedImmersion (p i)]
    (distinct : Function.Injective fun i ↦ p i default)
    (boundary : ∀ x : binaryProjectiveLine K, x ∉ Set.range (u ≫ (v₀)) ↔ ∃ i, p i default = x)
    (ψ : AddChar k S) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) :
    finrank S ((fourierCompactModuleFunctor (u ≫ (v₀)) S 1).obj ((arithmeticPullback u (ModuleCat.{0} S)).obj (F₀ ψ))) =
      (Finset.univ.filter fun i ↦ p i default ∈ Set.range (v₀)).card :=
  puncturedLine_firstRank u (v₀) p distinct boundary (F₀ ψ) (characterSheaf_isLocallyLine _ _ ψ)
    (EndpointOrthogonality.affineFiniteCharacter_vanish K k ψ odd nt 0) (EndpointOrthogonality.affineFiniteCharacter_vanish K k ψ odd nt 1)
end Character

end DimensionGrowth.Fourier
