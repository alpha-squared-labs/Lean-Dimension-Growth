/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzPencilCoefficientLift
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzCyclicStratumModel
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzTwistedLisseCoefficients
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteCutCohomology

/-! The same strata which trivialize a cyclic direct image on the geometric
line give finite local models for the integral signed coefficient there. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory Functor.OplaxMonoidal
open Stacks.ConstantSheaf Stacks.EtaleCohomology
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleLinearHom EtaleSpecialization
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] Sheaf.monoidalCategory moduleCat_hasLimitsOfSize
local instance (Z : Scheme.{0}) (W : Z.Etale) (R : Type) [Ring R] : HasWeakSheafify (Z.smallEtaleTopology.over W) (ModuleCat.{1} R) :=
  letI := hasSheafify_over_moduleCat.{1,0,0,1} Z.smallEtaleTopology R W
  inferInstance
variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
  {n r : ℕ} (P : ProjectivePencil k n r) (i level : ℕ) {R : Type} [CommRing R] [Algebra ℤ_[2] R] (θ : AddChar k R)
local notation "Y" => Spec (.of (Polynomial k))
local notation "Yg" => Spec (.of (Polynomial K))
local notation "base" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K)))
local notation "T" => (directImageTower 2 P.projection i).obj (op level)
local notation "F" => P.finiteTwistedSheaf i level R θ
local notation "Λ" => ZMod (2^(level+1))
local notation "gproj" => pullback.snd P.projection (base)
local notation "gC" => cyclicProperLevel (gproj) (2^(level+1)) i

/-- This holds for every change of coefficient ring, including nonflat
ones, on every stratum where the original small direct image is lisse. -/
theorem finiteTwistedSheaf_lisse {V : Scheme.{0}} (v : V ⟶ (Y))
    (lisse : ((arithmeticPullback v (ModuleCat.{0} ℤ_[2])).obj (T)).IsLocallyConstantIn _ (ModuleCat.isFG ℤ_[2])) :
    ((arithmeticPullback v (ModuleCat.{0} R)).obj (F)).IsLocallyConstantIn _ (ModuleCat.isFG R) := by
  let C := ArtinSchreierTwist.characterSheaf (Polynomial.X : Polynomial k)
    (ArtinSchreierTwist.finiteEtale_fibre k (Polynomial k) Polynomial.X).1 θ
  let H := arithmeticPullback v (ModuleCat.{0} R)
  let D := (extendCoeff (Y) (algebraMap ℤ_[2] R)).obj (T)
  let e := extendScalars_inverseImage (S := R) v (T)
  have ld := (extendScalars_finiteLisse (S := R) _ lisse).of_iso e.symm
  have ch := arithmeticPullback_locallyConstant (ModuleCat.{0} R) v C
    (ArtinSchreierTwist.characterSheaf_isLocallyLine _ _ θ)
  have fg (L : ModuleCat.{0} R) (iso : Nonempty (L ≅ ModuleCat.of R R)) : ModuleCat.isFG R L :=
    Module.Finite.equiv iso.some.toLinearEquiv.symm
  have both := tensorFiniteLisse _ _ ld (ch.mono fg)
  have := pullbackTensor_isIso v D C
  exact both.of_iso (asIso (δ H D C)).symm

/-- On a stratum of the cyclic proper direct image of the base-changed
pencil, the twisted original coefficient is finite locally constant over ℤ. -/
theorem geometricTwisted_integerLisse [Finite R] {V : Scheme.{0}} (h : V ⟶ (Yg))
    (lisse : IsFiniteTypeLocallyConstant.{1,0,1,0} (Λ) V.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (Λ) h).obj (gC))) :
    ((arithmeticPullback h (ModuleCat.{0} ℤ)).obj ((restrictCoeff (Yg) (Int.castRingHom R)).obj
      ((arithmeticPullback (base) (ModuleCat.{0} R)).obj (F)))).IsLocallyConstantIn _ (ModuleCat.isFG ℤ) := by
  let bc := cyclicProperLevel_baseChange P.projection (2^(level+1)) i (base)
  let e := (Stacks.EtaleCohomology.etaleModuleInverseImage.{0,0} (Λ) h).mapIso bc.symm ≪≫
    ((etaleModuleInverseImageCompIso.{0,0} (Λ) h (base)).app _).symm
  have small := towerLevel_finiteLisse_of_cyclic 2 P.projection (h ≫ (base)) i level
    (isFiniteTypeLocallyConstant_congr _ _ e lisse)
  have lc := (P.finiteTwistedSheaf_lisse i level θ _ small).of_iso
    ((arithmeticPullbackComp (ModuleCat.{0} R) h (base)).app (F))
  have fin (L : ModuleCat.{0} R) (fg : ModuleCat.isFG R L) : Finite L := by
    have : Module.Finite R L := fg
    exact Module.finite_of_finite R
  have intModels := BettiPhaseGraph.finiteLisse_restrictInt _ (lc.mono fin)
  exact intModels.of_iso ((fourierPullbackRestrictCoeff (Int.castRingHom R) h).app _).symm

end DimensionGrowth.Katz.ProjectivePencil
