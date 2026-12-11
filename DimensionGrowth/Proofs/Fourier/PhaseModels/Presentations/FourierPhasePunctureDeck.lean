/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseChartSquare
import all DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityDeckComparison
import all DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityVariableDeck
import all DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityInteriorDeck
import all DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityDerivedDeckStalk
import all DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityFiniteDeckStalk

/-! Cartesian descent on the punctured nonzero-frequency chart, with the
original phase cover and its inverse site translations. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open ArtinSchreierTwist EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type} [CommRing A] (ξ : A)
local notation "R" => InfinityFrequencyRing A
local notation "r₀" => algebraMap A (R) ξ
local notation "W" => Localization.Away (r₀)
local notation "U" => Localization.Away ξ
local notation "y" => infinityOrdinaryFrequency A
local notation "x" => (IsLocalization.Away.algebraMap_isUnit (S := (W)) (r₀)).unit
local notation "hx" => (IsLocalization.Away.algebraMap_isUnit (S := (W)) (r₀)).unit_spec.symm
local notation "yW" => Units.map (algebraMap (R) (W)).toMonoidHom (y)
local notation "r" => ((x⁻¹ * (yW) : (W)ˣ):(W))
local notation "j" => Spec.algebraMap A (U)
local notation "j₀" => Spec.algebraMap (R) (W)

/-- Forget the invertible frequency on the punctured affine chart. -/
def phasePunctureProjection : Spec (.of (W)) ⟶ Spec (.of (U)) :=
  Spec.map (CommRingCat.ofHom (IsLocalization.Away.map (U) (W) (algebraMap A (R)) ξ))

theorem phasePunctureProjection_square : IsPullback (j₀) (phasePunctureProjection ξ) (Spec.algebraMap A (R)) (j) := by
  let θ := algebraMap A (R)
  have : IsLocalization ((Submonoid.powers ξ).map θ) (W) := by rw [Submonoid.map_powers]; infer_instance
  apply isPullback_SpecMap_of_isPushout
  apply CommRingCat.isPushout_of_isLocalization θ _ _ (Submonoid.powers ξ)
  apply RingHom.ext
  intro b
  simp only [RingHom.comp_apply,IsLocalization.Away.map,IsLocalization.map_eq]
  rfl

variable (k : Type) [Field k] [Fintype k] [Algebra k A] [Nontrivial (Localization.Away (algebraMap A (InfinityFrequencyRing A) ξ))]
variable (p e : ℕ) (size : Fintype.card k = p^e)
local notation "T" => InfinityVariableFiniteRing (p^e) ξ
local notation "C" => siteObject k (r) (finiteEtale_fibre k (W) (r)).1
local notation "g" => (C).hom
local notation "h" => phasePunctureProjection ξ
local notation "v" => (g) ≫ (h)
local notation "π" => Spec.algebraMap (R) (T)
local notation "i" => Spec.map (CommRingCat.ofHom (phaseReciprocalMap k (r₀) (y) (x) (hx) _ size))

theorem phasePuncture_finiteSquare : IsPullback (i) (g) (π) (j₀) :=
  phaseReciprocalMap_square k (r₀) (y) (x) (hx) _ size

theorem phasePuncture_inputSquare : IsPullback (i) (v) (Spec.algebraMap A (T)) (j) := by
  have sq := (phasePuncture_finiteSquare ξ k p e size).paste_vert (phasePunctureProjection_square ξ)
  have fac : (π) ≫ Spec.algebraMap A (R) = Spec.algebraMap A (T) := by
    rw [← Spec.map_comp]
    exact congrArg (fun f : A →+* (T) => Spec.map (CommRingCat.ofHom f)) (IsScalarTower.algebraMap_eq A (R) (T)).symm
  rwa [fac] at sq

variable [IsDomain A] [Fact p.Prime] [CharP A p] (two : 2 ≤ p^e)
local instance : IsDomain (InfinityFrequencyRing A) := Localization.Away.isDomain Polynomial.X_ne_zero
local instance : CharP (InfinityFrequencyRing A) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
  simpa only [map_natCast,map_zero] using congrArg (algebraMap A (R)) (CharP.cast_eq_zero A p))
variable (a : k)
local notation "c" => algebraMap k A (-a)
include size in
omit [IsDomain A] [Fact p.Prime] [CharP A p] in
theorem phasePuncture_scalarFrob : (algebraMap k A (-a))^(p^e) = algebraMap k A (-a) := by
  rw [← size,← map_pow,FiniteField.pow_card]

local notation "fro" => phasePuncture_scalarFrob (A := A) k p e size a
local notation "d" => infinityVariableDeck p e two ξ (c) (fro)
local notation "hb" => infinityVariableDeck_over p e two ξ (c) (fro)
local notation "D" => coverDeckSchemeIso (C) (siteDeckIso (r) (finiteEtale_fibre k (W) (r)).1 a).symm
local notation "sq" => phasePuncture_inputSquare ξ k p e size

/-- The inverse site translation extends across infinity with its prescribed
negative scalar, as an equality of scheme morphisms on the puncture. -/
theorem phasePuncture_inverseDeck : (D).hom ≫ (i) = (i) ≫ (d).hom := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp,← Spec.map_comp]
  apply congrArg (fun f : (T) →+* Cover k (r) => Spec.map (CommRingCat.ofHom f))
  apply (phaseReciprocalMap_inverseDeck k (r₀) (y) (x) (hx) p e two size a (algebraMap A (R) (c)) _ _).symm
  rw [← IsScalarTower.algebraMap_apply k A (R),← IsScalarTower.algebraMap_apply k (R) (W)]

/-- On the actual phase cover, the Cartesian lift of the compactified
translation equals the inverse geometric translation of the character projector. -/
theorem phasePuncture_cartesianDeck : cartesianDeckIso (sq) (d) (hb) = (D) := by
  apply Iso.ext
  apply (sq).hom_ext
  · exact (cartesianDeckLift_fst (sq) (d) (hb)).trans (phasePuncture_inverseDeck ξ k p e size two a).symm
  · have hd : (D).hom ≫ (g) = (g) := MorphismProperty.Over.w (siteDeckIso (r) (finiteEtale_fibre k (W) (r)).1 a).inv
    have fixed : (D).hom ≫ (v) = (v) := by rw [← Category.assoc,hd]
    exact (cartesianDeckLift_snd (sq) (d) (hb)).trans fixed.symm

local notation "hd" => MorphismProperty.Over.w (siteDeckIso (r) (finiteEtale_fibre k (W) (r)).1 a).inv
omit [IsDomain A] in
private theorem inverseOverInput : (D).hom ≫ (v) = (v) := by
  have fixed : (D).hom ≫ (g) = (g) := (hd)
  rw [← Category.assoc,fixed]
private theorem cartesianOverPhase : (cartesianDeckIso (sq) (d) (hb)).hom ≫ (g) = (g) := by
  rw [phasePuncture_cartesianDeck]
  exact (hd)

variable (Λ : Type) [CommRing Λ]
local notation "sh" S:arg => EtaleModules.{0,0} Λ S
local notation "pb" f:arg => etaleModuleDerivedInverseImageGeneral.{0,0} Λ f
local notation "pf" f:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f
local notation "FI" => phaseDerivedCoverFinite (k := k) (r)
variable (K : DerivedCategory (EtaleModules.{0,0} Λ (Spec (CommRingCat.of (Localization.Away ξ)))))
local notation "input" K₀:arg => (pb (v)).obj K₀
local notation "up" K₀:arg => deckPullbackAt Λ (v) (D).hom (inverseOverInput ξ k a) K₀

/-- Finite direct image of the geometric inverse translation on the actual
interior chart, using descent of the Fourier input from the punctured line. -/
def phasePunctureInverseAction : (pf (g)).obj (input K) ⟶ (pf (g)).obj (input K) :=
  letI := (FI)
  finiteDerivedDeckAction Λ (g) (D) (hd) (input K) (up K).hom

local notation "op" K₀:arg => phasePunctureInverseAction ξ k a Λ K₀

private theorem finiteAction_congr {X Y U₀ : Scheme.{0}} (g₁ : X ⟶ Y) [IsFinite g₁] (v₁ : X ⟶ U₀)
    (K : DerivedCategory (EtaleModules.{0,0} Λ U₀)) {d₁ a₁ : X ≅ X} (eq : d₁ = a₁)
    (hd₁ : d₁.hom ≫ g₁ = g₁) (ha : a₁.hom ≫ g₁ = g₁) (wd : d₁.hom ≫ v₁ = v₁) (wa : a₁.hom ≫ v₁ = v₁) :
    finiteDerivedDeckAction Λ g₁ d₁ hd₁ _ (deckPullbackAt Λ v₁ d₁.hom wd K).hom =
      finiteDerivedDeckAction Λ g₁ a₁ ha _ (deckPullbackAt Λ v₁ a₁.hom wa K).hom := by
  subst a₁
  rfl

private theorem action_eq : letI := (FI)
    infinityInteriorFiniteDeck p e two ξ Λ (j) (i) (v) (sq) K (c) (fro) (g)
      (cartesianOverPhase ξ k p e size two a) = (op K) := by
  let := (FI)
  exact finiteAction_congr Λ (g) (v) K (phasePuncture_cartesianDeck ξ k p e size two a)
    (cartesianOverPhase ξ k p e size two a) (hd) (cartesianDeckLift_snd (sq) (d) (hb)) (inverseOverInput ξ k a)

variable (N : ℕ) (pos : 0 < N) (unit : IsUnit (N : A)) (van : (N : Λ) = 0)
    (l : ℤ) (lo : K.IsGE l) (z : GeometricPoint (Spec (CommRingCat.of (InfinityFrequencyRing A))))
    (zero : (Spec.preimage z.hom).hom (algebraMap A (InfinityFrequencyRing A) ξ) = 0) (n : ℤ)
local notation "pt" => (Scheme.pointSmallEtale z.hom).sheafFiber (A := ModuleCat.{1} Λ)
local notation "H" => DerivedCategory.homologyFunctor (sh (Spec (.of (R)))) n

include size two pos unit van lo zero in
/-- Each inverse translation of the original site cover acts as the identity
on the boundary stalk of the finite direct image of the pulled-back input. -/
theorem phasePunctureInverseAction_stalk : (pt).map ((H).map ((pf (j₀)).map (op K))) = 𝟙 _ := by
  let := (FI)
  let obs := (pf (j₀)) ⋙ (H) ⋙ (pt)
  have h₁ := congrArg obs.map (action_eq ξ k p e size two a Λ K)
  apply h₁.symm.trans
  exact infinityInteriorFiniteDeck_stalk p e two ξ Λ N pos unit van (j) (i) (v) (sq) K l lo n (c) (fro)
    z zero (g) (j₀) (phasePuncture_finiteSquare ξ k p e size).w.symm (cartesianOverPhase ξ k p e size two a)

end DimensionGrowth.Fourier
