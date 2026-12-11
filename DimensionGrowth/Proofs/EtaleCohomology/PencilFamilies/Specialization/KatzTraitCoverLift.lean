/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzFinitePunctureTrait
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzRowDeckTransitivity
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.AtPointCriteria
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.ExtendedEtale.PointwiseEtale
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-! The valuation criterion and the regular deck action at a finite
puncture of the Katz row cover. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open IsLocalRing
namespace DimensionGrowth.Katz
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine ProjectivePencil
open EllipticArtinSchreier DimensionGrowth.Fourier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

set_option quotPrecheck false
attribute [local instance 2000] IrreducibleSpace.connectedSpace
namespace RowCoverCompletion
attribute [local instance] finite curve smooth dominant rank
variable {K Ω : Type} [Field K] [IsAlgClosed K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
variable {D : Polynomial K} [IrreducibleSpace (parameterOpen D)] (Y : FiniteEtaleOver (parameterOpen D))
    [IsGalois Y] [ConnectedSpace Y.left] {r : ℕ} (C : RowCoverCompletion Y.hom r)
local notation "p" => C.projection
local notation "targetLine" => binaryProjectiveLine K

/-- One rational generic lift over the Laurent fraction field suffices for
étaleness at every point over a. No choice of a special sheet is required. -/
theorem etaleAt_of_traitGenericLift (a : K)
    (lift : Spec (.of (FractionRing (PowerSeries Ω))) ⟶ C.carrier)
    (hlift : lift ≫ C.projection = genericLift (Ω := Ω) ≫ trait (k := K) (algebraMap K Ω a) ≫ parameterLineChart K)
    (x : C.carrier) (hx : C.projection x = parameterLineChart K (parameterClosedPoint K a)) :
    EtaleAt C.projection x := by
  let t := trait (k := K) (algebraMap K Ω a) ≫ parameterLineChart K
  let S : ValuativeCommSq (p) :=
    { R := PowerSeries Ω
      K := FractionRing (PowerSeries Ω)
      i₁ := lift
      i₂ := t
      commSq := ⟨hlift⟩ }
  have vc : ValuativeCriterion.Existence (p) :=
    (show (ValuativeCriterion.Existence ⊓ @QuasiCompact) (p) from
      UniversallyClosed.eq_valuativeCriterion ▸ inferInstanceAs (UniversallyClosed (p))).1
  have := vc S
  let arc := S.commSq.lift
  have fac : arc ≫ (p) = t := S.commSq.fac_right
  let z := arc (closedPoint (PowerSeries Ω))
  have hz : (p) z = parameterLineChart K (parameterClosedPoint K a) :=
    (congrArg (fun v : Spec (.of (PowerSeries Ω)) ⟶ targetLine ↦ v (closedPoint (PowerSeries Ω))) fac).trans
      (congrArg (parameterLineChart K) (translatedTrait_closed (Ω := Ω) a))
  have : IsOpenImmersion C.inclusion := MorphismProperty.of_isPullback (P := @IsOpenImmersion) C.square.flip inferInstance
  have : Nonempty ((𝟭 Scheme).obj Y.left) := ‹ConnectedSpace Y.left›.toNonempty
  have : Nonempty Y.left := ‹ConnectedSpace Y.left›.toNonempty
  have : IsIntegral Y.left := isIntegral_of_isOpenImmersion C.inclusion
  obtain ⟨e,he,hez⟩ := deck_transitive Y C z x (hz.trans hx.symm)
  have : SmoothOfRelativeDimension 1 (lineBase K) := lineSmooth K
  have : Smooth (lineBase K) := SmoothOfRelativeDimension.smooth 1 _
  have : IsCurve K (lineBase K) := { topologicalKrullDim_eq_one := lineDimension K }
  have : JacobsonSpace (targetLine) := LocallyOfFiniteType.jacobsonSpace (lineBase K)
  have closed : IsClosed ({(p) z} : Set targetLine) := by
    rw [hz]
    apply isClosed_singleton_of_isLocallyClosed_singleton
    rw [← Set.image_singleton]
    have hm : (parameterClosedPoint K a).asIdeal.IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ (Polynomial.eval_surjective a)
    exact ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr hm).isLocallyClosed.image
      (parameterLineChart K).isOpenEmbedding.isInducing (parameterLineChart K).isOpenEmbedding.isOpen_range.isLocallyClosed
  have := isClosed_singleton_iff_isClosedImmersion.mp closed
  have : IsClosedImmersion ((p).fiberι ((p) z)) := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (IsPullback.of_hasPullback (p) ((targetLine).fromSpecResidueField ((p) z))).flip inferInstance
  have zclosed := ((p).fiberι ((p) z)).isClosedEmbedding.isClosedMap _ (isClosed_singleton (x := (p).asFiber z))
  rw [Set.image_singleton,(p).fiberι_asFiber] at zclosed
  have : IsDiscreteValuationRing (C.carrier.presheaf.stalk z) :=
    IsCurve.isDiscreteValuationRing_stalk_of_isClosed K ((p) ≫ lineBase K) zclosed
  have mm := map_maximalIdeal_of_traitParameter arc (p) (by rw [fac]; exact translatedTrait_parameter (Ω := Ω) a)
  have ff := Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (p) r
  obtain ⟨_,flat,fp⟩ := (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation (p)).mp ff
  let y := (p) z
  let : Algebra K ((targetLine).presheaf.stalk y) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (lineBase K).appTop ≫ (targetLine).presheaf.germ ⊤ y (by simp)).hom.toAlgebra
  have : IsAlgClosed ((targetLine).residueField y) := IsAlgClosed.of_ringEquiv K _
    (RingEquiv.ofBijective _ (closedPointResidue_bijective (lineBase K) y closed))
  have et : EtaleAt (p) z := by
    apply ((etaleAt_tfae (p) z).out 1 7).mpr
    refine ⟨Flat.stalkMap _ _,mm,?_⟩
    let := ((p).residueFieldMap z).hom.toAlgebra
    have := (finrank_residueField_le_of_isFiniteLocallyFreeOfRank (p) r z).1
    exact ⟨this,inferInstanceAs (Algebra.IsSeparable ((targetLine).residueField y) _)⟩
  rw [← hez]
  exact Stacks.FundamentalGroup.ExtendedEtaleFold.etaleAt_of_etaleAt_isOpenImmersion_comp
    e.hom (p) z (by rw [he]; exact et)

end RowCoverCompletion
end DimensionGrowth.Katz
