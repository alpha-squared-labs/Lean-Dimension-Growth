/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneGeometricDeckTwist
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneCompactWeightSources
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.Independence
import TauCeti.RingTheory.KrullDimension.Integral
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! The ordinary trace formula on each finite affine deck twist. All roots
come from its arithmetic compact cohomology in the original degree. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Polynomial
open Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    (j : E →ₐ[k] Alg k) (g : k × Bool) (D : DeckTwistCoordinates j g)
    {R : Type} [CommRing R] [Algebra E R] (r s : R)
local notation "P" => ArtinSchreierTwist.equation k (r-algebraMap E R D.offset)
local notation "T" => AdjoinRoot (P)
local notation "V" => affineDeckTwistRing j g D r s

theorem affineDeckTwist_finite : Module.Finite R (V) := by
  exact deckPairRing_finite k _ _

theorem affineRationalPoints_trace (S : Type) [CommRing S] [Algebra E S] [Algebra.FiniteType E S]
    (n : ℕ) (dim : ringKrullDim S ≤ n)
    (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e) (hp : 2 ≠ p)
    (ι : ℚ_[2] →+* ℂ) :
    ∃ roots : ℕ → Multiset ℂ, (∀ i, ∀ α ∈ roots i, CompactWeightSource E ι i α) ∧
      (Nat.card (S →ₐ[E] E) : ℂ) = ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i * (roots i).sum := by
  let Z := Spec (.of S)
  let f := Spec.algebraMap E S
  let B := BigEtaleSite.ofSet ({Z} : Set Scheme.{0})
  let X := B.obj Z (BigEtaleSite.contains_ofSet _ (Set.mem_singleton Z))
  have : LocallyOfFiniteType f := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace Z := inferInstanceAs (CompactSpace (Spec (.of S)))
  have : IsNoetherian Z := {}
  have : IsNoetherian X.obj := inferInstanceAs (IsNoetherian Z)
  have : QuasiCompact f := inferInstanceAs (QuasiCompact (Spec.algebraMap E S))
  have : IsSeparated f := inferInstanceAs (IsSeparated (Spec.algebraMap E S))
  let comp : CompactificationOf (Over.mk f) := Nonempty.some IsCofiltered.nonempty
  let F := LAdicSheaf.constantSystem B X 2
  let roots (i : ℕ) := (arithmeticCompactPolynomial B X f comp p e card hp ι F i).roots
  refine ⟨roots,fun i α h ↦ CompactWeightSource.stratum B X f comp p e card hp i le_rfl
    (Polynomial.isRoot_of_mem_roots h),?_⟩
  rw [← Nat.card_congr (affineRationalSections E S)]
  exact constantCompact_pointCount B X f comp p e card hp ι n ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim S).le.trans dim)

/-- Point count of the two affine equations as an alternating sum of
characteristic roots occurring on actual compact arithmetic groups. -/
theorem affineDeckTwist_trace [Algebra.FiniteType E R] (n : ℕ) (dim : ringKrullDim R ≤ n)
    (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e) (hp : 2 ≠ p)
    (ι : ℚ_[2] →+* ℂ) :
    ∃ roots : ℕ → Multiset ℂ, (∀ i, ∀ α ∈ roots i, CompactWeightSource E ι i α) ∧
      (Nat.card (Σ x : R →ₐ[E] E, {v : E // v^Fintype.card k-v = x r-D.offset} ×
        {w : E // D.scale*w^2 = x s}) : ℂ) =
        ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i * (roots i).sum := by
  let := affineDeckTwist_finite j g D r s
  let : Algebra.FiniteType E (V) := Algebra.FiniteType.trans (R := E) (S := R) (A := V) inferInstance inferInstance
  rw [← Nat.card_congr (affineDeckTwistPointsEquiv j g D r s)]
  exact affineRationalPoints_trace (V) n ((TauCeti.ringKrullDim_le_of_isIntegral (R := R) (S := V)).trans dim) p e card hp ι

end DimensionGrowth.Deligne
