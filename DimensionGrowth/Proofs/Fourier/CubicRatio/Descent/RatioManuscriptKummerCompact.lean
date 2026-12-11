/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptRelativeCompact
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiKummerPullback

/-! The actual compact row with its determinant Kummer factor on the
six-variable regular-pencil ratio chart, in the original two variables. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial MonoidalCategory Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.RatioLeray
open BettiIncidenceBaseChange DimensionGrowth.Fourier PhasePair
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
/-- Raising the coefficient universe preserves the actual Kummer sign
base-change isomorphism, with its given affine equation on each side. -/
def chartKummerPullback {A B : Type} [CommRing A] [CommRing B] (h : A →+* B) (u : A) (v : B)
    (eq : h u = v) (et : Algebra.Etale A (KummerSign.Cover u)) (et' : Algebra.Etale B (KummerSign.Cover v))
    (Λ : Type) [CommRing Λ] :
    (etaleModuleInverseImage.{0,0} Λ (Spec.map (CommRingCat.ofHom h))).obj (finiteKummerCoefficient u et Λ) ≅
      finiteKummerCoefficient v et' Λ := by
  letI : Algebra A B := h.toAlgebra
  let up := sheafCompose (Spec (.of B)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} Λ)
  exact (BettiPhaseGraph.liftedModuleInverseImage Λ (Spec.map (CommRingCat.ofHom h))).app (KummerSign.signSheaf u et Λ) ≪≫
    up.mapIso (KummerSign.signSheaf_baseChange u v eq et et' Λ)

/-- The square-root cover of an invertible determinant is étale in odd
characteristic, including when the chosen principal open is empty. -/
theorem chartKummerEtale {A : Type} [CommRing A] (v : A) (unit : IsUnit v) (two : IsUnit (2:A)) :
    Algebra.Etale A (KummerSign.Cover v) := by
  rcases subsingleton_or_nontrivial A with sub | nt
  · have := Module.subsingleton A (KummerSign.Cover v)
    apply RingHom.etale_algebraMap.mp
    exact RingHom.Etale.of_bijective ⟨fun _ _ _ ↦ Subsingleton.elim _ _,
      fun a ↦ ⟨0,Subsingleton.elim _ a⟩⟩
  · exact (KummerSign.cover_finiteEtale v unit two).1

variable {k : Type} [Field k]
local notation "loc" f:arg => Localization.Away f
local notation "sp" h:arg => Spec.map (CommRingCat.ofHom h)

variable {K : Type} [Field K] [Algebra k (LaurentPolynomial K)] [Fintype k] (U κ : K) (c : Bool)
local notation "R" => LaurentPolynomial K
local notation "S" => ratioTorusSource U c
local notation "π" => IsScalarTower.toAlgHom k (R) (S)
local notation "lift" F:arg => MvPolynomial.map (LaurentPolynomial.C : K →+* (R)) F
local notation "v" => (LaurentPolynomial.T 1 : R)
local notation "det₀" P:arg => lift (pencilPolynomial P).det
local notation "det₁" P:arg => MvPolynomial.map (π).toRingHom (det₀ P)
local notation "source" P:arg => loc (det₀ P)
local notation "target" P:arg => loc (det₁ P)
local notation "base" P:arg => chartProjection (det₀ P)
local notation "change" P:arg => chartChangeAlg (det₀ P) (π)
local notation "param" P:arg => IsScalarTower.toAlgHom k (S) (target P)

variable (P : Pencil K 6) (ν : Vec K 6) (l : Vec K 2)
    (J : CompactificationOf (Over.mk (determinantTorusProjection (K := K) P))) (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ)
    (E : BigEtaleSite.{0}) (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))

local notation "r₀" => chartFraction (det₀ P) (C (v) * (lift (pencilNumerator P ν l)))
local notation "w₀" => algebraMap (R) (S) (LaurentPolynomial.C (-κ)) *
  AdjoinRoot.root (Polynomial.X^2-(Polynomial.X-Polynomial.C (ratioTorusCoefficient U c)))
local notation "F₀" r:arg => affineFourierPhase k Λ ψ E o r
local notation "row" f:arg j:arg => relativeCompactCohomology Λ f j
local notation "pull" f:arg => etaleModuleInverseImage.{0,0} Λ f

local notation "a" => change P
local notation "b" => param P
local notation "d" => algebraMap (Poly (R) 2) (source P) (det₀ P)
local notation "d₁" => algebraMap (Poly (S) 2) (target P) (det₁ P)
local notation "N₁" => MvPolynomial.map (π).toRingHom (C (v) * (lift (pencilNumerator P ν l)))
local notation "fibreJ" => J.baseChange (determinantPencil_algebraCartesian (k := k) U c P)

theorem determinantTorusEtale (odd : (2:K) ≠ 0) : Algebra.Etale (source P) (KummerSign.Cover (d)) :=
  chartKummerEtale (d) (IsLocalization.Away.algebraMap_isUnit (det₀ P))
    (by simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr odd).map (algebraMap K (source P)))

omit [Fintype k] in
theorem determinantRatioEtale (odd : (2:K) ≠ 0) : Algebra.Etale (target P) (KummerSign.Cover (d₁)) :=
  chartKummerEtale (d₁) (IsLocalization.Away.algebraMap_isUnit (det₁ P))
    (by simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr odd).map ((a).toRingHom.comp (algebraMap K (source P))))

/-- The extra phase, original regular fraction and actual determinant
sign on the base-changed pencil compute its relative compact cohomology
in every degree at this finite coefficient level. -/
def determinantKummerRelativeCompactIso (odd : (2:K) ≠ 0) (i : ℤ) :
    (row (sp (b).toRingHom) (fibreJ)) ((finiteKummerCoefficient (d₁) (determinantRatioEtale (k:=k) U c P odd) Λ) ⊗
      (F₀ (chartFraction (det₁ P) (N₁) + (b) (w₀)))) i ≅
      ((pull (Spec.algebraMap (R) (S))).obj ((row (base P) J)
        ((finiteKummerCoefficient (d) (determinantTorusEtale P odd) Λ) ⊗ (F₀ (r₀))) i)) ⊗ (F₀ (w₀)) := by
  have den : (a) (d) = (d₁) := (chartChangeAlg_apply ..).trans (chartChange_fraction (det₀ P) (π).toRingHom 0).1
  have fr : (a) (r₀) = chartFraction (det₁ P) (N₁) := (chartChangeAlg_apply ..).trans (chartChange_fraction _ _ _).2
  rw [←fr]
  let t := chartKummerPullback (a).toRingHom (d) (d₁) den (determinantTorusEtale P odd) (determinantRatioEtale (k:=k) U c P odd) Λ
  let H := DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLowerShriek.{0,0} (sp (b).toRingHom) (fibreJ) Λ ⋙
    DerivedCategory.Plus.homologyFunctor _ i
  exact H.mapIso (t.symm ⊗ᵢ Iso.refl _) ≪≫
    determinantRelativeCompactIso U κ c P ν l J Λ ψ E o (finiteKummerCoefficient (d) (determinantTorusEtale P odd) Λ) i

end DimensionGrowth.RatioLeray
