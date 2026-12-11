/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierDeckRestriction
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteStalkDeck
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityDeckComparison
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityDirectImage
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityBoundaryLift

/-! On the chart of Katz–Laumon 2.4.2 with invertible frequency, evaluate
the finite direct-image deck maps on the actual cohomology sheaf from
Cartesian base change. At the unique boundary lift each translation is
trivial on the direct-image stalk. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EtaleCompactSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {A : Type} [CommRing A] [IsDomain A] (p e : ℕ) [Fact p.Prime] [CharP A p] (hq : 2 ≤ p^e) (ξ : A)
local notation "R" => InfinityFrequencyRing A
local notation "T" => InfinityVariableFiniteRing (p^e) ξ
local notation "π" => Spec.algebraMap (R) (T)
local notation "b" => Spec.algebraMap A (T)
local notation "r" => algebraMap A (R) ξ
local notation "y" => infinityOrdinaryFrequency A
local instance : IsDomain (InfinityFrequencyRing A) := Localization.Away.isDomain Polynomial.X_ne_zero
variable (Λ : Type) [CommRing Λ] (N : ℕ) (pos : 0 < N) (unit : IsUnit (N : A)) (van : (N : Λ) = 0)
    {U V : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [QuasiCompact j] [QuasiSeparated j]
    (i : V ⟶ Spec (.of (InfinityVariableFiniteRing (p^e) ξ))) (v : V ⟶ U) (sq : IsPullback i v (Spec.algebraMap A (InfinityVariableFiniteRing (p^e) ξ)) j)
    (K : DerivedCategory (EtaleModules.{0,0} Λ U)) (l : ℤ) (lo : K.IsGE l) (n : ℤ)
local notation "M" => ModuleCat.{1} Λ
local notation "H" X:arg => DerivedCategory.homologyFunctor (EtaleModules.{0,0} Λ X) n
local notation "pf" f:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f
local notation "pb" f:arg => etaleModuleDerivedInverseImageGeneral.{0,0} Λ f
local notation "low" => (H (Spec (.of A))).obj ((pf j).obj K)
local notation "high" => (H (Spec (.of (T)))).obj ((pf i).obj ((pb v).obj K))
local notation "D" => Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} Λ (π)
local notation "iso₀" => baseChangeDirectImageCohomologyIso Λ j (b) i v sq.w.symm K n
  (infinityFiniteChart_generalBaseChange p e hq ξ Λ N pos unit van j i v sq K l lo)
variable (c : A) (hc : c^(p^e) = c)
local notation "a" => infinityVariableDeck p e hq ξ c hc
local notation "hb" => infinityVariableDeck_over p e hq ξ c hc
local notation "hπ" => infinityVariableDeck_over_frequency p e hq ξ c hc

/-- The geometric finite direct-image deck map with coefficients on the
actual upstairs cohomology sheaf, descended by the canonical Cartesian
base change isomorphism. -/
def infinityFiniteCohomologyDeck : (D).obj (high) ⟶ (D).obj (high) :=
  (directImageDeckComparison (π) (a) (hπ) (M)).hom.app (high) ≫ (D).map
    (((isoRestriction (a) (M)).mapIso (iso₀)).inv ≫ (deckArithmeticIso (b) (a) (hb) (M)).hom.app (low) ≫ (iso₀).hom)

local notation "act" => infinityFiniteCohomologyDeck p e hq ξ Λ N pos unit van j i v sq K l lo n
variable (z : GeometricPoint (Spec (CommRingCat.of (InfinityFrequencyRing A)))) (zero : (Spec.preimage z.hom).hom (algebraMap A (InfinityFrequencyRing A) ξ) = 0)
local notation "pt" => Scheme.pointSmallEtale z.hom
include zero in
/-- Every additive translation acts identically on the finite direct-image
stalk of this cohomology sheaf at a boundary frequency. -/
theorem infinityFiniteCohomologyDeck_stalk : (pt).sheafFiber.map ((act) c hc) = 𝟙 _ := by
  have hq' : 0 < p^e := by omega
  have : Module.Finite (R) (T) := Module.Finite.of_basis (infinityFiniteBasis (p^e) (r) (y) hq')
  have : IsFinite (π) := (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap (R) (T)))).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)
  let t := infinityBoundaryLift (p^e) hq' (r) (y) z.hom zero
  exact properUniqueLiftDeckStalk_ofIso (π) (a) (hπ) z t
    (infinityBoundaryLift_over (p^e) hq' (r) (y) z.hom zero)
    (infinityBoundaryLift_unique (p^e) hq' (r) (y) z.hom zero) (b) (hb) (low) (high) (iso₀)

include zero in
/-- The character-weighted sum of these geometric operators on the actual
finite direct-image stalk is zero in every cohomological degree. -/
theorem infinityFiniteCohomologyDeck_characterSum {k : Type} [Field k] [Fintype k] [Algebra k A]
    (split : ∀ t : k, t^(p^e) = t) (ψ : AddChar k Λ) (hψ : ∑ t : k, ψ t = 0)
    (w : ((pt).sheafFiber (A := M)).obj ((D).obj (high))) :
    ∑ t : k, ψ t • (((pt).sheafFiber (A := M)).map ((act) (algebraMap k A t) (by rw [← map_pow,split]))) w = 0 := by
  simp only [infinityFiniteCohomologyDeck_stalk p e hq ξ Λ N pos unit van j i v sq K l lo n _ _ z zero,
    ModuleCat.id_apply]
  rw [← Finset.sum_smul,hψ,zero_smul]

local notation "P" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "upstairs" => (pf i).obj ((pb v).obj K)
local notation "deckD" => cartesianDeckDirectImage Λ j (b) i v sq (a) (hb) K
local notation "ρ" => EtaleSiteComparison.moduleRestrictionIso Λ (a).hom (a) (Iso.refl _)
local notation "α" => ((P (a).hom).mapDerivedCategoryHomologyFunctorIso n).inv.app (upstairs)
local notation "R₁" => isoRestriction (a) (M)

/-- Push forward the action of the lifted Cartesian automorphism itself:
take cohomology of its derived base change map and then apply finite
direct image with the geometric deck comparison. -/
def infinityCartesianFiniteDeck : (D).obj (high) ⟶ (D).obj (high) :=
  (directImageDeckComparison (π) (a) (hπ) (M)).hom.app (high) ≫ (D).map
    ((ρ).inv.app (high) ≫ (α) ≫ (H (Spec (.of (T)))).map (deckD))

/-- The actual upstairs derived action, after cohomology and finite pushforward,
equals the geometric operator obtained by descent on the cohomology sheaf. -/
theorem infinityCartesianFiniteDeck_eq : infinityCartesianFiniteDeck p e hq ξ Λ j i v sq K n c hc =
    (act) c hc := by
  have h := infinityFiniteChart_generalBaseChange p e hq ξ Λ N pos unit van j i v sq K l lo
  have coh := cartesianDeckDirectImage_cohomology Λ j (b) i v sq (a) (hb) K n h
  have res := sheafDeckPullbackAt_eq_restriction Λ (b) (a) (hb) (low)
  let E := iso₀
  let U := (deckArithmeticIso (b) (a) (hb) (M)).hom.app (low)
  have nat : (R₁).map E.inv ≫ (ρ).inv.app _ = (ρ).inv.app (high) ≫ (P (a).hom).map E.inv :=
    (ρ).inv.naturality E.inv
  change _ ≫ (D).map ((ρ).inv.app (high) ≫ (α) ≫ (H (Spec (.of (T)))).map (deckD)) =
    _ ≫ (D).map ((R₁).map E.inv ≫ U ≫ E.hom)
  apply congrArg (_ ≫ ·)
  apply (D).congr_map
  rw [coh,res]
  change (ρ).inv.app (high) ≫ (P (a).hom).map E.inv ≫ ((ρ).hom.app _ ≫ U) ≫ E.hom = _
  rw [← Category.assoc,← nat,Category.assoc,Category.assoc,← Category.assoc ((ρ).inv.app _),
    Iso.inv_hom_id_app,Category.id_comp]

local notation "actual" => infinityCartesianFiniteDeck p e hq ξ Λ j i v sq K n

include zero pos unit van lo in
/-- On the boundary stalk every translation of the actual upstairs
ordinary derived direct image induces the identity after finite pushforward. -/
theorem infinityCartesianFiniteDeck_stalk : (pt).sheafFiber.map ((actual) c hc) = 𝟙 _ := by
  rw [infinityCartesianFiniteDeck_eq p e hq ξ Λ N pos unit van j i v sq K l lo n c hc]
  exact infinityFiniteCohomologyDeck_stalk p e hq ξ Λ N pos unit van j i v sq K l lo n c hc z zero

include zero pos unit van lo in
/-- The weighted sum of the actual Cartesian deck actions vanishes on every
cohomology stalk at infinity of invertible frequency. -/
theorem infinityCartesianFiniteDeck_characterSum {k : Type} [Field k] [Fintype k] [Algebra k A]
    (split : ∀ t : k, t^(p^e) = t) (ψ : AddChar k Λ) (hψ : ∑ t : k, ψ t = 0)
    (w : ((pt).sheafFiber (A := M)).obj ((D).obj (high))) :
    ∑ t : k, ψ t • (((pt).sheafFiber (A := M)).map ((actual) (algebraMap k A t) (by rw [← map_pow,split]))) w = 0 := by
  simp only [infinityCartesianFiniteDeck_eq p e hq ξ Λ N pos unit van j i v sq K l lo n]
  exact infinityFiniteCohomologyDeck_characterSum p e hq ξ Λ N pos unit van j i v sq K l lo n z zero split ψ hψ w

end DimensionGrowth.Fourier
