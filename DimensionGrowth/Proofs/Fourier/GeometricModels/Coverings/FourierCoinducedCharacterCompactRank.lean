/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierCoinducedWeightKernelStalk
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularKernelSheafFromStalk
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierPolynomialSwan
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierCyclicCharacterKernel
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularSheafDeckPeriod
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularDirectImageRanks
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierRegularDeckCompactRanks

/-! Compact cohomology of a character coinduced from an odd cyclic
subgroup, realized as a geometric deck weight in every degree. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
open scoped IntermediateField
namespace DimensionGrowth.Fourier
open EtaleCompactSections EllipticArtinSchreier ArtinSchreierInfinity
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
private def compactIsoOfKernel {U X : Scheme.{0}} {S : Type} [Field S]
    (j : U ⟶ X) [IsOpenImmersion j] {A Y : EtaleLinearHom.ModSheaf U S}
    (t : CategoryTheory.End Y) (a : Sˣ) (m : ℕ)
    (hm : (m : S) ≠ 0) (ha : a^m = 1) (ht : t^m = 1)
    (c : A ≅ kernel (show Y ⟶ Y from t.asHom - (a:S) • 𝟙 Y)) (i : ℕ) :
    (fourierCompactModuleFunctor j S i).obj A ≃ₗ[S]
      Module.End.eigenspace (((fourierCompactModuleFunctor j S i).map t.asHom).hom) (a:S) :=
  ((fourierCompactModuleFunctor j S i).mapIso c).toLinearEquiv.trans
    (cyclicCharacterKernelCompactEquiv j t a m hm ha ht i)

variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
  {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q)
  (C : CommonConductorCover Q) (B : SubgroupPermutationCover D C ⊥)
variable (S : Type) [Field S] [Finite S] [CharP S 2]
  (H : Subgroup (C.N ≃ₐ[RatFunc (Alg k)] C.N)) (χ : H →* Sˣ)
local notation "U" => (coordinatePuncturedLine (Alg k) P).toScheme
local notation "CoverObj" => (⟨Over.mk B.cover.hom, inferInstanceAs (Etale B.cover.hom)⟩ : (U).Etale)
local notation "G" => Gal(C.N/RatFunc (Alg k))
local notation "res" => AlgEquiv.restrictNormalHom (F := RatFunc (Alg k)) (K₁ := GenericPoint (Alg k)) C.N
local notation "ρ" => (Representation.coind H.subtype (characterLine χ)).comp (res)
namespace SubgroupPermutationCover
local notation "M" => ModuleCat.{0} S
local notation "F" => (constantSheaf B.cover.left.smallEtaleTopology (M)).obj (ModuleCat.of S S)
local notation "Y" => (show Sheaf (U).smallEtaleTopology (M) from (etaleModuleDirectImage B.cover.hom S).obj (F))
local notation "deck" g:arg => (show (Y) ⟶ (Y) from schemeConstantDeck (CoverObj) S (regularOpenDeck D C B g) (regularOpenDeck_over D C B g))
local instance tailFinite : IsFinite B.cover.hom := B.cover.prop.1
local instance tailEtale : Etale B.cover.hom := B.cover.prop.2
local notation "Hc" d:arg => fourierCompactModuleFunctor D.u S d
/-- The original local system is the kernel of the indicated geometric
deck weight, for every realization of the coinduced character. -/
def coinducedWeightKernelIso (h : H) (generator : ∀ x : H, ∃ n : ℕ, h ^ n = x)
    (A : GenericCurveLocalSystem (Alg k) D.u (ρ)) :
    A.F ≅ kernel (show (Y) ⟶ (Y) from (deck (h : G)) - (χ h : S) • 𝟙 (Y)) :=
  coinducedWeightKernelIsoOfStalkModel D C B S H χ h
    (coinducedWeightKernelStalkModel D C B S H χ h generator) A

/-- A realization of the coinduced character on the original curve has the
same compact cohomology in every degree as the indicated actual deck weight. -/
def coinducedCharacterCompactEquiv (h : H) (generator : ∀ x : H, ∃ n : ℕ, h ^ n = x)
    (odd : Odd (orderOf (h : G))) (A : GenericCurveLocalSystem (Alg k) D.u (ρ)) (i : ℕ) :
    (Hc i).obj A.F ≃ₗ[S] Module.End.eigenspace ((Hc i).map (deck (h : G))).hom (χ h : S) := by
  let m := orderOf (h : G)
  have hm : (m : S) ≠ 0 := fun z ↦ (Nat.not_even_iff_odd.mpr odd)
    (even_iff_two_dvd.mpr ((CharP.cast_eq_zero_iff S 2 m).mp z))
  have root : (χ h)^m = 1 := by
    rw [←map_pow,show m = orderOf h from orderOf_injective H.subtype Subtype.coe_injective h,pow_orderOf_eq_one,map_one]
  exact compactIsoOfKernel D.u (CategoryTheory.End.of (deck (h : G))) (χ h) m hm root
    (regularSheafDeck_period D C B S (h : G) (regularOpenDeck_over D C B (h : G))) (coinducedWeightKernelIso D C B S H χ h generator A) i

theorem coinducedCharacterFirstRank (h : H) (generator : ∀ x : H, ∃ n : ℕ, h ^ n = x)
    (odd : Odd (orderOf (h : G))) (A : GenericCurveLocalSystem (Alg k) D.u (ρ)) :
    finrank S ((Hc 1).obj A.F) = finrank S (Module.End.eigenspace ((Hc 1).map (deck (h : G))).hom (χ h : S)) :=
  (coinducedCharacterCompactEquiv D C B S H χ h generator odd A 1).finrank_eq
end SubgroupPermutationCover
end DimensionGrowth.Fourier
