/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzCharacterOrderTop
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzPencilTraitPoints
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderTensorLift
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierPhasePullback
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactModuleDiagram
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SeparablyClosedFieldCohomology

/-! Passage from the finite-order vanishing on the projective-line chart
to the derived compact image and the Artin–Schreier kernel of compact Leray. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EtaleSpecialization EtaleLinearHom
open BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize Sheaf.monoidalCategory
  isMonoidal_W_etaleModules
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Compact
variable {R K : Type} [CommRing R] [Finite R] [Field K] [IsAlgClosed K]
  {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [IsSeparated g] [LocallyOfFiniteType g] [QuasiCompact g] (J D : CompactificationOf (Over.mk g))
  (F : ModSheaf X R) (d : ℕ)
local notation "liftM" => sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} R)
local notation "sg" => DerivedCategory.Plus.singleFunctor _ 0
local notation "hd" => DerivedCategory.Plus.homologyFunctor _ (d : ℤ)

/-- On a geometric point the small compact group detects vanishing of the
cohomology sheaf of the actual lower shriek, for any compactification. -/
theorem compactRow_zero_of_small
    (small : Subsingleton ((fourierCompactModuleFunctor D.immersion R d).obj F)) :
    IsZero ((hd).obj ((derivedLowerShriek.{0,0} g J R).obj ((sg).obj ((liftM).obj F)))) := by
  let V := (sg).obj ((liftM).obj F)
  let W := (derivedLowerShriek.{0,0} g D R).obj V
  let Γ := etaleModuleGlobalSections.{0,0} R (Spec (.of K))
  have := isEquivalence_etaleModuleGlobalSections_of_isSepClosed R K
  let coord := EndpointOrthogonality.compactLinearCoordinates R K g D d F
  have z := ModuleCat.isZero_iff_subsingleton.mpr coord.symm.injective.subsingleton
  let e := etaleModuleDerivedGlobalSectionsHomologyIsoOfIsSepClosed K R W (d : ℤ)
  have hz : IsZero (Γ.obj ((hd).obj W)) := z.of_iso e.symm
  have zero : IsZero ((hd).obj W) := by
    rw [IsZero.iff_id_eq_zero]
    apply Γ.map_injective
    exact hz.eq_of_src _ _
  let change := (derivedLowerShriekCompactificationIso g J D R).app ⟨V,isTorsionPlus_of_finite R _ _⟩
  exact zero.of_iso ((hd).mapIso change)
end Compact

variable {k K : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K] [Algebra k K]
    {n r : ℕ} (P : ProjectivePencil k n r) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (B : BigEtaleSite.{0}) (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj
      (Stacks.ArtinSchreier.cover k (Polynomial k) Polynomial.X))
    (J : CompactificationOf (Over.mk (Spec.algebraMap K (Polynomial K))))
local notation "Y" => Spec (.of (Polynomial k))
local notation "Yg" => Spec (.of (Polynomial K))
local notation "u" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K)))
local notation "g" => Spec.algebraMap K (Polynomial K)
local notation "Rₘ" m:arg => characterOrderLevel ι ψ (m+1)
local notation "θ" m:arg => orderTraceCharacterLevel ι ψ k (m+1)
local notation "Eₘ" m:arg => extendCoeff (Y) (algebraMap ℤ_[2] (Rₘ m))
local notation "row" i:arg m:arg => (Eₘ m).obj ((directImageTower 2 P.projection i).obj (op m))
local notation "liftK" m:arg => sheafCompose (Yg).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Rₘ m))
local notation "smallPull" m:arg => arithmeticPullback (u) (ModuleCat.{0} (Rₘ m))
local notation "bigPull" m:arg => etaleModuleInverseImage.{0,0} (Rₘ m) (u)
local notation "N" m:arg => (bigPull m).obj (affineLineArtinSchreierSheaf k (Rₘ m) (θ m) B o)
local notation "Fq" i:arg m:arg => (liftK m).obj ((smallPull m).obj (row i m))
local notation "sg" => DerivedCategory.Plus.singleFunctor _ 0

/-- On the geometric line the lifted finite twist is the tensor of the
lifted direct-image coefficient with the precise kernel used by Leray. -/
def liftedOrderTwist (i m : ℕ) :
    (liftK m).obj ((smallPull m).obj (P.finiteTwistedSheaf i m (Rₘ m) (θ m))) ≅ (Fq i m) ⊗ (N m) := by
  let C := ArtinSchreierTwist.characterSheaf (Polynomial.X : Polynomial k)
    (ArtinSchreierTwist.finiteEtale_fibre k (Polynomial k) Polynomial.X).1 (θ m)
  have := pullbackTensor_isIso (u) (row i m) C
  let split : (smallPull m).obj ((row i m) ⊗ C) ≅ (smallPull m).obj (row i m) ⊗ (smallPull m).obj C :=
    asIso (CategoryTheory.Functor.OplaxMonoidal.δ (smallPull m) (row i m) C)
  let a := (liftK m).mapIso split
  let U := (smallPull m).obj (row i m)
  let V := (smallPull m).obj C
  let sh := presheafToSheaf (Yg).smallEtaleTopology (ModuleCat.{0} (Rₘ m))
  let tensor : (tensorCoefficientRight V).obj U ≅ U ⊗ V :=
    (CategoryTheory.Functor.Monoidal.μIso sh U.obj V.obj).symm ≪≫ ((sheafificationIso U).symm ⊗ᵢ (sheafificationIso V).symm)
  let b := (liftedTensorCoefficientRight (Rₘ m) ((smallPull m).obj C)).app ((smallPull m).obj (row i m))
  let c := ((liftedModuleInverseImage (Rₘ m) (u)).app C).symm ≪≫
    (bigPull m).mapIso (multiplierAffineLineCharacterIso (θ m) B o).some
  exact a ≪≫ (liftK m).mapIso tensor.symm ≪≫ b ≪≫ (Iso.refl _ ⊗ᵢ c)

/-- For every positive precision, the finite-order top vanishing also
holds for the twisted derived compact image on the geometric line. -/
theorem finiteTopVanishes.derivedOrderCompactTwo (top : P.finiteTopVanishes) (odd : ringChar k ≠ 2)
    (nt : ψ ≠ 1) (i m : ℕ) :
    IsZero ((DerivedCategory.Plus.homologyFunctor _ 2).obj ((derivedLowerShriek.{0,0} (g) J (Rₘ m)).obj
      ((sg).obj ((Fq i m) ⊗ (N m))))) := by
  have : IsProper (lineBase K) := lineProper K
  have : LocallyOfFiniteType (g) := locallyOfFiniteType_specPolynomial K
  let D := TauCeti.Compactification.ofHom (parameterLineChart K) (lineBase K) (chart_over K)
  let L := EndpointOrthogonality.stacksCompactification D
  let S := (smallPull m).obj (P.finiteTwistedSheaf i m (Rₘ m) (θ m))
  have small := top.orderTwistedCompactTwo P ι ψ odd nt K i m
  have z := compactRow_zero_of_small (g) J L S 2 small
  let e := liftedOrderTwist (K := K) P ι ψ B o i m
  exact z.of_iso ((DerivedCategory.Plus.homologyFunctor _ 2).mapIso
    ((derivedLowerShriek.{0,0} (g) J (Rₘ m)).mapIso ((sg).mapIso e.symm)))

end DimensionGrowth.Katz.ProjectivePencil
