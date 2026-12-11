/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactCharacterCover
import all DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactCharacterEigenspace
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Divisors.ParameterProductCurveComponents
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPolynomialCover
import TauCeti.AlgebraicGeometry.Normalization.Basic
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseDirectProjector

/-! Character cohomology for a rational phase on a punctured parameter line,
inside the cohomology of the actual complete normalized Artin–Schreier cover. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
namespace DimensionGrowth.Fourier
open ArtinSchreierTwist EtaleCompactSections EllipticArtinSchreier EtaleCompactSections.ParameterProjectiveLine
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem monoQuasiSeparated {X Y : Scheme.{0}} (f : X ⟶ Y) [Mono f] : QuasiSeparated f := AlgebraicGeometry.instQuasiSeparatedOfMonoScheme f

/-- A deck automorphism on a dense chart extends canonically to the relative normalization. -/
def relativeNormalizationDeck {V X : Scheme.{0}} (f : V ⟶ X) [QuasiCompact f] [QuasiSeparated f]
    (a : V ≅ V) (w : a.hom ≫ f = f) : f.normalization ≅ f.normalization where
  hom := f.normalizationMap f a.hom w
  inv := f.normalizationMap f a.inv (by simpa only [← Category.assoc,a.inv_hom_id,Category.id_comp] using congrArg (a.inv ≫ ·) w.symm)
  hom_inv_id := by rw [Scheme.Hom.normalizationMap_comp]; simp
  inv_hom_id := by rw [Scheme.Hom.normalizationMap_comp]; simp

variable {k K : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K] [Algebra k K]
    {P : K[X]} [NeZero P] (r : Localization.Away P)
local notation "A" => Localization.Away P
local notation "et" => (finiteEtale_fibre k (A) r).1
local notation "V" => siteObject k r (et)
local notation "π" => Spec.algebraMap (A) (Cover k r)
local notation "j" => (parameterCompactification K P).j
local notation "f" => (π) ≫ (j)
local instance : Nontrivial (A) := (Localization.Away.isDomain (NeZero.ne P)).toNontrivial
local instance : IsFinite (π) := phaseFinite (k := k) r
local instance : Etale (π) := (V).prop
local instance : QuasiSeparated (j) := by
  have : Mono (j) := inferInstanceAs (Mono (parameterCompactification K P).j)
  exact monoQuasiSeparated (j)
local instance : QuasiSeparated (f) := AlgebraicGeometry.quasiSeparated_comp (π) (j)
attribute [local instance] finiteCoverNormalization_open
omit [IsAlgClosed K] in
open scoped WithZero in
/-- One genuine pole of positive order prime to the characteristic makes
the entire additive cover integral, including for nonprime constant fields. -/
theorem rationalPhaseCoverIntegral_of_pole (φ : (A) →+* RatFunc K) (inj : Function.Injective φ)
    (v : Valuation (RatFunc K) ℤᵐ⁰) [v.IsTrivialOn K] {m : ℕ}
    (pole : v.ord (φ r) = -(m:ℤ)) (pos : 0 < m) (nd : ¬ ringChar k ∣ m) :
    IsIntegral (V).left := by
  let p := ringChar k
  let : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let : CharP K p := (Algebra.charP_iff k K p).mp inferInstance
  let : CharP (RatFunc K) p := (Algebra.charP_iff K (RatFunc K) p).mp inferInstance
  let : Algebra (ZMod p) k := ZMod.algebra _ _
  let : IsDomain (A) := Localization.Away.isDomain (NeZero.ne P)
  have irr (h : k) (nh : h ≠ 0) : Irreducible (Polynomial.X^p-Polynomial.X-Polynomial.C (algebraMap k (RatFunc K) h * φ r) : (RatFunc K)[X]) := by
    rw [IsScalarTower.algebraMap_apply k K (RatFunc K) h]
    simpa only [map_zero,add_zero] using artinSchreier_primeToPole_irreducible (p := p)
      v pole pos nd ((map_ne_zero (algebraMap k K)).mpr nh) (0:K)
  let : IsDomain (Cover k r) := topTwist_chartCover_isDomain (p := p) φ inj r irr
  change IsIntegral (Spec (.of (Cover k r)))
  infer_instance

variable [IsIntegral (Spec (.of (Cover k r)))]
local instance : IsFinite (f).fromNormalization := parameterCover_normalization_finite K P («V» := Spec (.of (Cover k r))) (π)

variable (Λ : Type) [CommRing Λ] (d : ℕ) (ψ : AddChar k Λ) (unit : IsUnit (Fintype.card k : Λ))
local notation "M" => ModuleCat.{0} Λ
local notation "L" => (constantSheaf (V).left.smallEtaleTopology (M)).obj (ModuleCat.of Λ Λ)
local notation "i" => (f).toNormalization
local notation "sh" => compactFiniteShapiro (finiteCoverNormalization_isPullback (π) (j)).flip Λ d (L)
local notation "E" => (fourierCompactModuleFunctor (i) Λ d).obj (L)
local notation "W" => compactPhaseCharacterSpace r Λ (j) d ψ
local notation "a₀" a:arg => coverDeckSchemeIso (V) (siteDeckIso r (et) a).symm
local notation "ha" a:arg => MorphismProperty.Over.w (siteDeckIso r (et) a).inv
omit [IsAlgClosed K] [IsIntegral (Spec (.of (Cover k r)))] in
private theorem inverseDeckOver (a : k) : (a₀ a).hom ≫ (π) = (π) := ha a
local notation "b₀" a:arg => relativeNormalizationDeck (f) (a₀ a) (by rw [← Category.assoc,inverseDeckOver])

/-- The character summand in the constant-coefficient compact cohomology
of the covering curve. Its membership criterion is geometric deck pullback below. -/
def rationalPhaseCoverSpace : Submodule Λ (E) := (W).map (sh).toLinearMap

/-- The original finite-coefficient character cohomology on the parameter line
and its summand on the normalized covering curve are linearly equivalent. -/
def rationalPhaseCoverEquiv :
    (fourierCompactModuleFunctor (j) Λ d).obj (characterSheaf r (et) ψ) ≃ₗ[Λ]
      rationalPhaseCoverSpace r Λ d ψ :=
  (compactPhaseCharacterEquiv r Λ (j) d ψ unit).trans ((sh).submoduleMap (W))

local notation "Ab" => AddCommGrpCat.{0}
local notation "fo" => sheafCompose (f).normalization.smallEtaleTopology (forget₂ (M) (Ab))
local notation "Z" => AddCommGrpCat.of (ULift.{0} ℤ)

/-- Pull back a class on the covering curve by the actual inverse translation,
extended to the normalization, with the canonical map on constant coefficients. -/
def rationalPhaseInversePullback (a : k) (x : (E)) : (E) := by
  let b := b₀ a
  let u := inv (isoRestrictionConstant (a₀ a) (M) (ModuleCat.of Λ Λ))
  have hi : (a₀ a).hom ≫ (i) = (i) ≫ b.hom := ((f).toNormalization_normalizationMap (f) _ _).symm
  let w := (openDeckExtensionIso (a₀ a) b hi (L)).inv ≫ (extensionByZero (i) Λ).map u
  exact Sheaf.H.map.{0,0,0,1} ((fo).map w) d
    (Sheaf.H.pullback.{0,0,0,0,1,0,1} (isoRestriction b (Ab))
      (isoRestrictionConstant b (Ab) (Z)) (compactAbelianSheaf (i) (L)) d x)

omit [IsAlgClosed K] in
/-- The summand consists exactly of classes fixed by every character-weighted
geometric inverse deck pullback on the cover itself. -/
theorem mem_rationalPhaseCoverSpace (x : (E)) :
    x ∈ rationalPhaseCoverSpace r Λ d ψ ↔ ∀ a : k, ψ a • rationalPhaseInversePullback r Λ d a x = x := by
  obtain ⟨y,rfl⟩ := (sh).surjective x
  change (sh) y ∈ (W).map (sh).toLinearMap ↔ _
  rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
  change (y ∈ ⨅ a : k, (ψ a • ((fourierCompactModuleFunctor (j) Λ d).map (phaseInverseDeck r Λ a)).hom).fixedSubmodule) ↔ _
  simp only [Submodule.mem_iInf,LinearMap.mem_fixedSubmodule_iff]
  apply forall_congr'
  intro a
  have hi : (a₀ a).hom ≫ (i) = (i) ≫ (b₀ a).hom := ((f).toNormalization_normalizationMap (f) _ _).symm
  have hb : (b₀ a).hom ≫ (f).fromNormalization = (f).fromNormalization := (f).normalizationMap_fromNormalization (f) _ _
  have nat : (sh) ((fourierCompactModuleFunctor (j) Λ d).map (phaseInverseDeck r Λ a) y) =
      rationalPhaseInversePullback r Λ d a ((sh) y) :=
    compactFiniteShapiro_deck (finiteCoverNormalization_isPullback (π) (j)).flip Λ d (a₀ a) (b₀ a)
      hi (ha a) hb (L) (inv (isoRestrictionConstant (a₀ a) (M) (ModuleCat.of Λ Λ))) y
  rw [← nat,← map_smul]
  exact (sh).injective.eq_iff.symm

end DimensionGrowth.Fourier
