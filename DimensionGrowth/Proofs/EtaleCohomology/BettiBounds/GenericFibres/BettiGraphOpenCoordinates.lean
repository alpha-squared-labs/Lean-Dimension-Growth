/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphCoordinateRing
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactOpenCoordinates
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityPhaseCoordinatePullback

/-! Change coordinates simultaneously on a constructible phase's affine
closure and on the interior of its cut. All maps of the integral coefficient
diagram are retained when taking compact cohomology on the transported open. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Topology
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections FourierConstructibleCurve
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] {n : ℕ} (S : Set (Vec K n)) (P Q : Poly K n)
local notation "G" => graph S (fun x ↦ eval x P) (fun x ↦ eval x Q)
local notation "A" => fourierComponentRing S
local notation "B" => fourierComponentRing G

abbrev projection : Spec (.of (B)) ⟶ Spec (.of (A)) :=
  Spec.map (CommRingCat.ofHom (projectionPull S P Q).toRingHom)

instance projection_isIso : IsIso (projection S P Q) := by
  let φ := CommRingCat.ofHom (projectionPull S P Q).toRingHom
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr (coordinateRingEquiv S P Q).bijective
  exact inferInstanceAs (IsIso (Spec.map φ))

theorem projection_over : projection S P Q ≫ Spec.algebraMap K (A) = Spec.algebraMap K (B) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (projectionPull S P Q).commutes))

variable {X Y : Scheme.{0}} (φ : Y ⟶ X) [IsIso φ] (U : X.Opens) (V : Y.Opens)
    (eq : (V : Set Y) = φ ⁻¹' (U : Set X))

include eq in
theorem open_range : Set.range (V.ι ≫ φ) = Set.range U.ι := by
  change Set.range ((φ : Y → X) ∘ (V.ι : V.toScheme → Y)) = Set.range U.ι
  rw [Set.range_comp,Scheme.Opens.range_ι,Scheme.Opens.range_ι,eq]
  exact Set.image_preimage_eq _ (show Function.Surjective φ from φ.homeomorph.surjective)

/-- Projection restricted to the corresponding open subschemes. -/
def projectedOpenIso : V.toScheme ≅ U.toScheme :=
  IsOpenImmersion.isoOfRangeEq (V.ι ≫ φ) U.ι (open_range φ U V eq)

theorem projectedOpenIso_fac : (projectedOpenIso φ U V eq).hom ≫ U.ι = V.ι ≫ φ :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

variable {J : Type} [Category J] {R : Type} [CommRing R]
variable (D : J ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
    (T : J ⥤ Sheaf Y.smallEtaleTopology (ModuleCat.{0} R))
    (coeff : D ⋙ arithmeticPullback φ (ModuleCat.{0} R) ≅ T)

set_option maxHeartbeats 550000 in
open EndpointOrthogonality in
/-- The compact diagrams for two open presentations on one proper model.
The coefficient comparison is a natural isomorphism on the index category. -/
@[no_expose] def openCompactTower {Z : Scheme.{0}} (j : U.toScheme ⟶ Z) [IsOpenImmersion j] (d : ℕ) :
    D ⋙ etaleModuleOpenRestriction U.ι R ⋙ fourierCompactModuleFunctor j R d ≅
      T ⋙ etaleModuleOpenRestriction V.ι R ⋙ fourierCompactModuleFunctor ((projectedOpenIso φ U V eq).hom ≫ j) R d := by
  let e := projectedOpenIso φ U V eq
  let M := ModuleCat.{0} R
  let H := fourierCompactModuleFunctor (e.hom ≫ j) R d
  let fromOpen := (arithmeticPullbackOpenRestriction M U.ι).symm
  let toOpen := arithmeticPullbackOpenRestriction M V.ι
  let move := compactOpenCoordinates e U.ι (V.ι ≫ φ) (projectedOpenIso_fac φ U V eq) j R d
  let comp := arithmeticPullbackComp M V.ι φ
  let pbV := arithmeticPullback V.ι M
  let base := Functor.isoWhiskerRight fromOpen (fourierCompactModuleFunctor j R d) ≪≫
    move ≪≫ Functor.isoWhiskerRight comp H
  let first := Functor.isoWhiskerLeft D base
  let middle := Functor.isoWhiskerRight coeff (pbV ⋙ H)
  let last := Functor.isoWhiskerLeft T (Functor.isoWhiskerRight toOpen H)
  exact first ≪≫ middle ≪≫ last

end DimensionGrowth.BettiPhaseGraph
