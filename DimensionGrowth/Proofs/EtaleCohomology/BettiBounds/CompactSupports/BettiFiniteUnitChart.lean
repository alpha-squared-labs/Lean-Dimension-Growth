/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.GeometricKummerUnitChart
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierConstructibleSchemeDomain

/-! On a finite fibre the reduced affine closure and the intrinsic unit
chart have the same underlying points, indexed by the original tuples. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
namespace DimensionGrowth
open FourierConstructibleCurve
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {n : ℕ} (S : Set (Vec K n))

/-- The evaluations are all scheme points of the reduced finite closure. -/
theorem bettiFiniteClosure_points (finite : S.Finite) : Function.Bijective
    (fun x : S ↦ affinePoint S ⟨x.val,zeroLocus_vanishingIdeal_le S x.property⟩) := by
  let f (x : S) := affinePoint S ⟨x.val,zeroLocus_vanishingIdeal_le S x.property⟩
  refine ⟨fun x y h ↦ Subtype.ext (congrArg (fun t : zeroLocus K (vanishingIdeal K S) ↦ t.val) (affinePoint_injective S h)),?_⟩
  have : Finite S := finite.to_subtype
  have closed (x : S) : IsClosed ({f x} : Set (PrimeSpectrum (fourierComponentRing S))) :=
    (f x).isClosed_singleton_iff_isMaximal.mpr
      (RingHom.ker_isMaximal_of_surjective _ (fun a ↦ ⟨algebraMap K _ a,(evaluation S _).commutes a⟩))
  have cl : IsClosed (Set.range f) := by
    rw [← Set.iUnion_singleton_eq_range]
    exact isClosed_iUnion_of_finite closed
  have ideal : PrimeSpectrum.vanishingIdeal (Set.range f) = ⊥ := by
    apply bot_unique
    intro t ht
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective t
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro x hx
    exact (PrimeSpectrum.mem_vanishingIdeal ..).mp ht (f ⟨x,hx⟩) (Set.mem_range_self _)
  apply Set.range_eq_univ.mp
  rw [← cl.closure_eq,← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,ideal,PrimeSpectrum.zeroLocus_bot]

namespace ConstructiblePhaseModel
variable {k : Type} [Field k] {S : Set (Vec (Alg k) n)} {u : Vec (Alg k) n → Alg k}
    (U : ConstructiblePhaseModel (k := k) S u) (nz : ∀ x ∈ S, u x ≠ 0)
local notation "Ω" => Alg k
local notation "Q" => fourierComponentRing S
local notation "a" => Spec.algebraMap (Q) U.unitChart

def bettiUnitPoint (x : S) : Spec (.of Ω) ⟶ Spec (.of U.unitChart) :=
  Spec.map (CommRingCat.ofHom (U.unitChartPoint ⟨x.val,zeroLocus_vanishingIdeal_le S x.property⟩
    x.property (nz _ x.property)).toRingHom)

private theorem unitPoint_base (x : S) : a (U.bettiUnitPoint nz x default) =
    affinePoint S ⟨x.val,zeroLocus_vanishingIdeal_le S x.property⟩ := by
  let z := (⟨x.val,zeroLocus_vanishingIdeal_le S x.property⟩ : zeroLocus Ω (vanishingIdeal Ω S))
  have eq : U.bettiUnitPoint nz x ≫ a = Spec.map (CommRingCat.ofHom (evaluation S z).toRingHom) := by
    rw [bettiUnitPoint,Spec.algebraMap,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro t
    exact U.unitChartPoint_base z x.property (nz _ x.property) t
  change (U.bettiUnitPoint nz x ≫ a) default = _
  rw [eq,Subsingleton.elim (default : Spec (.of Ω)) (IsLocalRing.closedPoint Ω),evaluation_image]

theorem bettiUnitPoint_bijective (finite : S.Finite) :
    Function.Bijective (fun x : S ↦ U.bettiUnitPoint nz x default) := by
  have full := bettiFiniteClosure_points S finite
  constructor
  · intro x y h
    exact full.injective ((U.unitPoint_base nz x).symm.trans
      ((congrArg (fun t ↦ (a) t) h).trans (U.unitPoint_base nz y)))
  · intro y
    obtain ⟨x,hx⟩ := full.surjective (a y)
    exact ⟨x,(a).isOpenEmbedding.injective ((U.unitPoint_base nz x).trans hx)⟩

theorem bettiUnitPoint_inside (x : S) : U.bettiUnitPoint nz x default ∈ U.unitChartLocus := by
  change a (U.bettiUnitPoint nz x default) ∈ U.locus
  rw [U.unitPoint_base nz x]
  exact (U.membership _).mpr x.property

end ConstructiblePhaseModel
end DimensionGrowth
