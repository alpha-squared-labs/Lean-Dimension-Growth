/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierSupport
import StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegree
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleOpenClosedTriangle
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.AffineLineTopDirectImageRankOne

/-! The surviving higher direct image of one multiplier is the direct image
from its scheme-theoretic zero locus, with the original remaining phase
and the top compact direct image of the affine line. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Polynomial
open Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem closedCoefficient_unit_isIso (R : Type) [CommRing R] {V Z X : Scheme.{0}}
    (i : Z ⟶ X) [IsClosedImmersion i] (u : V ⟶ X) [IsOpenImmersion u]
    (h : Set.range u.base = (Set.range i.base)ᶜ) (G : EtaleModules.{0,0} R X)
    (van : IsZero ((etaleModuleInverseImage.{0,0} R u).obj G)) :
    IsIso ((etaleModuleInverseImageAdj.{0,0} R i).unit.app G) := by
  obtain ⟨_,seq⟩ := shortExact_etaleModuleExtensionByZero_directImage.{0,0} R i u h G
  apply seq.isIso_g_iff.mpr
  apply (etaleModuleExtensionByZero.{0,0} R u).map_isZero
  exact van.of_iso ((etaleModuleInverseImageRestrictionIso R u).app G).symm

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] (n : ℕ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin L)).obj (cover L (Polynomial L) Polynomial.X))
    {S : Type} [CommRing S] [Algebra L S]
    (j₀ : CompactificationOf (Over.mk (affineLineStructureMap L)))
    (j : CompactificationOf (Over.mk (Spec.algebraMap S (Polynomial S)))) (a b : S)
local notation "Rₙ" => characterOrderLevel ι ψ n
local notation "ASₙ" => affineLineArtinSchreierSheaf L (Rₙ) (orderTraceCharacterLevel ι ψ L n) B o
local notation "Mod" A:arg => EtaleModules.{0,0} (Rₙ) (Spec (.of A))
local notation "pb" f:arg => etaleModuleInverseImage.{0,0} (Rₙ) f
local notation "eqIdeal" => Ideal.span ({a} : Set S)
local notation "Z" => S ⧸ (eqIdeal)
local notation "i" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (eqIdeal)))
local notation "topLine" => (DerivedCategory.Plus.homologyFunctor _ 2).obj
  ((derivedLowerShriek.{0,0} (affineLineStructureMap L) j₀ (Rₙ)).obj
    ((DerivedCategory.Plus.singleFunctor _ 0).obj (𝟙_ (Mod (Polynomial L)))))

local notation "closedTwist" G:arg => (etaleModuleDirectImage.{0,0} (Rₙ) (i)).obj
  ((pb (Spec.algebraMap L (Z))).obj (topLine) ⊗ ((pb (i)).obj G ⊗
    (pb (multiplierConstantMap (F := L) (Ideal.Quotient.mk (eqIdeal) b))).obj (ASₙ)))

/-- The factor occurring in the closed direct image is geometric rank one
over the original finite order quotient at every precision. -/
theorem multiplierTop_locallyRankOne (odd : ringChar k ≠ 2) :
    Stacks.ConstantSheaf.IsLocallyConstantWith (Rₙ) (Spec (.of L)).smallEtaleTopology
      (fun E ↦ Nonempty (E ≃ₗ[Rₙ] (Rₙ))) (topLine) :=
  isLocallyConstantWith_homology_two_derivedLowerShriek_tensorUnit L (Rₙ) (orderTraceLevel_cardUnit ι ψ L n odd) j₀

local notation "base" f:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f))

/-- Any affine presentation of the equation quotient can be used when
further multiplier variables are still present. -/
theorem multiplierDirectImage_two_presentation {A : Type} [CommRing A] [Algebra L A]
    (f : S →ₐ[L] A) (surj : Function.Surjective f) (ker : RingHom.ker f.toRingHom = eqIdeal)
    (G : Mod S) (hG : IsLocallyFreeEtaleModule (Rₙ) G) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) :
    Nonempty (multiplierDirectImage (F := L) (Rₙ) a b G (ASₙ) j 2 ≅
      (etaleModuleDirectImage.{0,0} (Rₙ) (base f)).obj
        ((pb (Spec.algebraMap L A)).obj (topLine) ⊗ ((pb (base f)).obj G ⊗
          (pb (multiplierConstantMap (F := L) (f b))).obj (ASₙ)))) := by
  let D := multiplierDirectImage (F := L) (Rₙ) a b G (ASₙ) j 2
  let loc := IsScalarTower.toAlgHom L S (Localization.Away a)
  let u := Spec.algebraMap S (Localization.Away a)
  have : IsOpenImmersion u := Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of S) a
  have : IsClosedImmersion (base f) := IsClosedImmersion.spec_of_surjective _ surj
  have area : Set.range u.base = (Set.range (base f).base)ᶜ := by
    change Set.range (PrimeSpectrum.comap (algebraMap S (Localization.Away a))) =
      (Set.range (PrimeSpectrum.comap f.toRingHom))ᶜ
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away a) a, PrimeSpectrum.basicOpen_eq_zeroLocus_compl,
      range_comap_of_surjective _ _ surj, ker]
    exact congrArg (fun V : Set (PrimeSpectrum S) ↦ Vᶜ) (PrimeSpectrum.zeroLocus_span ({a} : Set S)).symm
  have van : IsZero ((pb u).obj D) := multiplierDirectImage_offZero ι ψ L n B o j₀ j a b G hG odd nt loc
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a) 2
  have : IsIso ((etaleModuleInverseImageAdj.{0,0} (Rₙ) (base f)).unit.app D) :=
    closedCoefficient_unit_isIso (Rₙ) (base f) u area D van
  let e := (multiplierDirectImage_onZero_two ι ψ L n B o j₀ j a b G hG f
    (show a ∈ RingHom.ker f.toRingHom by rw [ker]; exact Ideal.subset_span (Set.mem_singleton a))).some
  exact ⟨asIso ((etaleModuleInverseImageAdj.{0,0} (Rₙ) (base f)).unit.app D) ≪≫
    (etaleModuleDirectImage.{0,0} (Rₙ) (base f)).mapIso e⟩

/-- The degree two sheaf on the entire parameter scheme, with support on
the actual closed subscheme cut out by the equation. -/
theorem multiplierDirectImage_two_fromClosed (G : Mod S) (hG : IsLocallyFreeEtaleModule (Rₙ) G)
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) :
    Nonempty (multiplierDirectImage (F := L) (Rₙ) a b G (ASₙ) j 2 ≅
      closedTwist G) := by
  exact multiplierDirectImage_two_presentation ι ψ L n B o j₀ j a b (Ideal.Quotient.mkₐ L (eqIdeal))
    Ideal.Quotient.mk_surjective (Ideal.mk_ker) G hG odd nt

/-- The derived calculation with an independently presented quotient ring. -/
theorem multiplierCompact_presentation {A : Type} [CommRing A] [Algebra L A]
    (f : S →ₐ[L] A) (surj : Function.Surjective f) (ker : RingHom.ker f.toRingHom = eqIdeal)
    (G : Mod S) (hG : IsLocallyFreeEtaleModule (Rₙ) G) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) :
    Nonempty ((derivedLowerShriek.{0,0} (Spec.algebraMap S S[X]) j (Rₙ)).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (multiplierIntegrand (F := L) (Rₙ) a b G (ASₙ))) ≅
      (DerivedCategory.Plus.singleFunctor _ 2).obj ((etaleModuleDirectImage.{0,0} (Rₙ) (base f)).obj
        ((pb (Spec.algebraMap L A)).obj (topLine) ⊗ ((pb (base f)).obj G ⊗
          (pb (multiplierConstantMap (F := L) (f b))).obj (ASₙ))))) := by
  let K := (derivedLowerShriek.{0,0} (Spec.algebraMap S S[X]) j (Rₙ)).obj
    ((DerivedCategory.Plus.singleFunctor _ 0).obj (multiplierIntegrand (F := L) (Rₙ) a b G (ASₙ)))
  obtain ⟨e⟩ := DerivedCategory.nonempty_iso_singleFunctor_homologyFunctor_of_isZero
    (DerivedCategory.Plus.ι.obj K) 2 (fun q hq ↦ multiplierDirectImage_concentrated ι ψ L n B o j₀ j a b G hG odd nt q hq)
  let top := (multiplierDirectImage_two_presentation ι ψ L n B o j₀ j a b f surj ker G hG odd nt).some
  exact ⟨DerivedCategory.TStructure.t.plus.fullyFaithfulι.preimageIso (e ≪≫
    (DerivedCategory.singleFunctor (Mod S) 2).mapIso top ≪≫
    ((DerivedCategory.Plus.singleFunctorιIso (Mod S) 2).app _).symm)⟩

/-- The whole relative compactly supported complex is the closed-locus
coefficient, placed in cohomological degree two. -/
theorem multiplierCompact_fromClosed (G : Mod S) (hG : IsLocallyFreeEtaleModule (Rₙ) G)
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) :
    Nonempty ((derivedLowerShriek.{0,0} (Spec.algebraMap S S[X]) j (Rₙ)).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (multiplierIntegrand (F := L) (Rₙ) a b G (ASₙ))) ≅
      (DerivedCategory.Plus.singleFunctor _ 2).obj (closedTwist G)) := by
  exact multiplierCompact_presentation ι ψ L n B o j₀ j a b (Ideal.Quotient.mkₐ L (eqIdeal))
    Ideal.Quotient.mk_surjective (Ideal.mk_ker) G hG odd nt

end DimensionGrowth.BettiPhaseGraph
