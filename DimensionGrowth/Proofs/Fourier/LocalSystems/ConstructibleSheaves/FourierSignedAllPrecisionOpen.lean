/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedPrecisionTower
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.HomologySequenceSerre
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LowerShriekHomologyRestrictScalars
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.BoundednessTorsion
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuotientScalarsLocallyConstant
import StacksFrontier.CategoryTheory.Abelian.SerreClass.WeakInverseImage

/-! A single generic open works for all cohomological degrees and all
positive dyadic precisions of the signed coefficient on a chart. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EtaleCompactSections EllipticArtinSchreier EtaleLinearHom KummerSign
  ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (u : A) (et : Algebra.Etale A (Cover u)) (r : A)
  (B : BigEtaleSite.{0}) (Y : B.Scheme) [CompactSpace Y.obj] [QuasiSeparatedSpace Y.obj]
  (π : Spec (.of A) ⟶ Y.obj) [IsSeparated π] [LocallyOfFinitePresentation π] [QuasiCompact π]
  (j : CompactificationOf (Over.mk π))
local notation "O" => ↥(characterOrder ι ψ)
local notation "Iₙ" n:arg => (Ideal.span ({(2:O)} : Set (O)))^((n:ℕ)+1)
local notation "q" n:arg => Ideal.Quotient.mk (Iₙ n)
local notation "R" n:arg => characterOrderLevel ι ψ ((n:ℕ)+1)
local notation "qₙ" n:arg => (orderLevelMap ι ψ ((n:ℕ)+1)).comp (modPow k (n+1))
local notation "G" n:arg => finiteEtaleSignedCoefficient (qₙ n) u et r (originalOrderCharacter ι ψ n)
local notation "T" => signedPrecisionDiagram ι ψ u et r
local notation "H" n:arg i:arg => signedOrderCompactCohomology u et r B Y π j ι ψ n i
local notation "D" i:arg => lowerShriekHomology (O) π j i

private theorem compactSingle_negative {R₀ : Type} [CommRing R₀] {X Z : Scheme.{0}}
    (f : X ⟶ Z) (J : CompactificationOf (Over.mk f)) (F : EtaleModules.{0,0} R₀ X)
    {i : ℤ} (hi : i<0) :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ i).obj ((derivedLowerShriek.{0,0} f J R₀).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) := by
  let single := (DerivedCategory.Plus.singleFunctor _ 0).obj F
  have : ((derivedLowerShriek.{0,0} f J R₀).obj single).IsGE 0 := isGE_derivedLowerShriek_obj R₀ f J single 0
  exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 i hi

/-- The actual finite-ring compact cohomology restricts to the integral
order cohomology of the fixed-category tower, in every degree. -/
def signedPrecision_compactIso (n : ℕ) (i : ℤ) :
    (D i).obj ((T).obj (op (n+1))) ≅ (etaleModuleRestrictScalars (q n) Y.obj).obj (H n i) := by
  let V := etaleModuleRestrictScalars (q n) Y.obj
  cases i with
  | ofNat m =>
    exact (D (m:ℤ)).mapIso (signedPrecisionDiagram_levelIso ι ψ u et r n) ≪≫
      (lowerShriekHomologyRestrictScalarsIso (q n) π j m).app (G n) ≪≫
      V.mapIso ((lowerShriekHomologyIsoSingle (R n) π j m).app (G n))
  | negSucc m =>
    let i := Int.negSucc m
    have neg : i<0 := Int.negSucc_lt_zero m
    have left := (compactSingle_negative π j ((T).obj (op (n+1))) neg).of_iso
      ((lowerShriekHomologyIsoSingle (O) π j i).app _)
    have right := V.map_isZero (compactSingle_negative π j (G n) neg)
    exact left.isoZero ≪≫ right.isoZero.symm

omit [CompactSpace Y.obj] [QuasiSeparatedSpace Y.obj] [IsSeparated π] [LocallyOfFinitePresentation π] [QuasiCompact π] in
/-- On any fixed parameter scheme mapping to the target, local constancy in
every degree at the first precision propagates to all positive precisions.
In particular this preserves any chosen locally closed stratum. -/
theorem signedOrder_allPrecisions_afterInverseImage (unit : IsUnit u) (odd : ringChar k ≠ 2) {Z : Scheme.{0}} (g : Z ⟶ Y.obj)
    (first : ∀ i : ℤ,IsFiniteTypeLocallyConstant (R 0) Z.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (R 0) g).obj (H 0 i))) :
    ∀ n : ℕ,∀ i : ℤ,IsFiniteTypeLocallyConstant (R n) Z.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (R n) g).obj (H n i)) := by
  have : IsNoetherianRing (O) := IsNoetherianRing.of_finite ℤ_[2] (O)
  let J := Z.smallEtaleTopology
  let pull := etaleModuleInverseImage.{0,0} (O) g
  let localClass : ObjectProperty (EtaleModules.{0,0} (O) Z) := IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} J (O)
  let P := localClass.inverseImage pull
  have : localClass.IsWeakSerreClass := isWeakSerreClass_isFiniteTypeLocallyConstantModuleSheaf _ _
  have : P.IsWeakSerreClass := ObjectProperty.isWeakSerreClass_inverseImage localClass pull
  have equiv (n : ℕ) (i : ℤ) : P ((D i).obj ((T).obj (op (n+1)))) ↔
      IsFiniteTypeLocallyConstant (R n) J ((etaleModuleInverseImage.{0,0} (R n) g).obj (H n i)) := by
    let e := pull.mapIso (signedPrecision_compactIso ι ψ u et r B Y π j n i) ≪≫
      (etaleModuleInverseImageRestrictScalars (q n) g).app (H n i)
    exact (ObjectProperty.prop_iff_of_iso (IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} J (O)) e).trans
      (Stacks.ModuleSheaf.isFiniteTypeLocallyConstantModuleSheaf_restrictQuotientScalars_iff.{0,0,1,0} J (O) (Iₙ n) _)
  intro n
  have all (m : ℕ) : ∀ i : ℤ,P ((D i).obj ((T).obj (op (m+1)))) := by
    induction m with
    | zero => exact fun i ↦ (equiv 0 i).mpr (first i)
    | succ m ih =>
      obtain ⟨f,w,h⟩ := signedPrecisionDiagram_successor ι ψ u et r unit odd (m+1)
      exact prop_singleHomology_X₂_of_shortExact (derivedLowerShriek.{0,0} π j (O)) P h
        (fun i ↦ (equiv 0 i).mpr (first i)) ih
  exact fun i ↦ (equiv n i).mp (all n i)

/-- The first precision selects one generic neighbourhood for the ordinary
compact direct images of the original signed coefficient at all levels and
in all degrees. On an irreducible target the neighbourhood is dense. -/
theorem signedOrder_allPrecisionsGenericOpen [IsReduced Y.obj] (hA : B.Contains (Spec (.of A)))
    (unit : IsUnit u) (odd : ringChar k ≠ 2) {η : Y.obj} (hη : η ∈ genericPoints Y.obj) :
    ∃ V : Y.obj.Opens,η ∈ V ∧ ∀ n : ℕ,∀ i : ℤ,IsFiniteTypeLocallyConstant (R n) V.toScheme.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (R n) V.ι).obj (H n i)) := by
  have two : IsUnit (2:A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k A)
  obtain ⟨V,hV,first⟩ := signedCompact_allDegreesGenericOpen (qₙ 0) u et r
    (originalOrderCharacter ι ψ 0) B hA Y π j unit two hη
  exact ⟨V,hV,signedOrder_allPrecisions_afterInverseImage ι ψ u et r B Y π j unit odd V.ι first⟩

end DimensionGrowth.Fourier
