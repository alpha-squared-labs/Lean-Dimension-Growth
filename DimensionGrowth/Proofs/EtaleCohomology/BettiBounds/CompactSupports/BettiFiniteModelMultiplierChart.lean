/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierPresentationRanks
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierChartPresentation

/-! Pull the actual finite-field towers to the geometric equation model,
then transport them to the zero fibre of the bounded ambient phase. -/
@[expose] public noncomputable section
open MvPolynomial AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology MonoidalCategory
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleLinearHom EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {m : ℕ} (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra L (Alg k)]
    (E : Finset (Poly L m)) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "Ω" => Alg k
local notation "O" => ↥(characterOrder ι ψ)
local notation "P" => Poly Ω m
local notation "F" => E.image (MvPolynomial.map (algebraMap L Ω))
local notation "B" => equationRing (F)
local notation "Q" => equationRing E
local notation "r" => (F).card
local notation "w" => Spec.map (CommRingCat.ofHom (equationDescentMap (k := k) L E))
local notation "base" A:arg => Spec (CommRingCat.of A)
local notation "D" x:arg => orderTraceDiagram ι ψ L x
local notation "pb" f:arg => arithmeticPullback f (ModuleCat.{0} (O))
local notation "liftMod" A:arg => sheafCompose (base A).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
variable (h : Poly (Alg k) m) (unit : IsUnit (Ideal.Quotient.mk
    (equationIdeal (E.image (MvPolynomial.map (algebraMap L (Alg k))))) h))
local notation "S" => multiplierChartAlgebra (L := L) h
local notation "l" => algebraMap (P) (Localization.Away h)
local notation "v" => multiplierChartGround (L := L) h
local notation "a" => multiplierChartEquation h (F)
local notation "A" => ↥(multiplierRing (S) (r))
local notation "Z" => ↥(multiplierZeroRing (r) (S) (a))
local notation "z" => multiplierZeroMap (r) (S) (a)
local notation "π" => multiplierSpec (multiplierGround (S) (r))
local notation "g" => multiplierSpec (V := CommAlgCat.of L Ω) (W := S) (v)
local notation "i₀" => multiplierSpec (z)
local notation "eqv" => multiplierChartZeroEquiv (L := L) h (F) unit
local notation "s" => Spec.map (CommRingCat.ofHom (eqv).toRingHom)

include unit in
private def finiteChartMap : (Q) →ₐ[L] (Z) := by
  letI : Algebra L (B) := ((algebraMap Ω (B)).comp (algebraMap L Ω)).toAlgebra
  have scalar (c : L) : (eqv) (algebraMap L (B) c) = algebraMap L (Z) c :=
    (multiplierChartZeroEquiv_scalar (L := L) h (F) unit (algebraMap L Ω c)).trans
      ((congrArg (z) ((v).commutes c)).trans ((z).commutes c))
  let e : (B) →ₐ[L] (Z) := { (eqv).toRingHom with commutes' := scalar }
  exact e.comp (equationDescentAlgHom L E)

omit [Fintype k] [Fintype L] [Algebra k L] in
private theorem finiteChartMap_coordinate (j : Fin m) :
    finiteChartMap L E h unit (rawCoordinate E j) = (z) ((l) (X j)) := by
  change (eqv) (equationDescentMap (k := k) L E (rawCoordinate E j)) = _
  rw [equationDescentMap_coordinate]
  exact multiplierChartZeroEquiv_mk (L := L) h (F) unit (X j)

omit [Fintype k] [Fintype L] [Algebra k L] in
private theorem finiteChartMap_over : (s) ≫ Spec.algebraMap Ω (B) = (i₀) ≫ (g) := by
  rw [Spec.algebraMap, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (multiplierChartZeroEquiv_scalar (L := L) h (F) unit)))

attribute [local instance] multiplierRing_nontrivial
variable [Nontrivial ↥(multiplierChartAlgebra (L := L) h)] [Nontrivial (equationRing E)]
    (C : TauCeti.Compactification (Spec.algebraMap (Alg k)
      (equationRing (E.image (MvPolynomial.map (algebraMap L (Alg k))))))) (j : Fin m)
local notation "b" => (l) (X j)
local notation "Tx" => ((D (multiplierLinearPhase (r) (a) (b))) ⋙ liftMod (A))

include odd nt unit in
theorem finiteModel_additiveMultiplierRank (d : ℕ) (jx : CompactificationOf (Over.mk ((π) ≫ (g)))) :
    orderSystemRank ι ψ C.j d ((D (rawCoordinate E j)) ⋙ pb (w)) =
      multiplierCompactOrderRank ι ψ ((π) ≫ (g)) jx ((d:ℤ)+2*(r)) (Tx) := by
  have : Nontrivial (B) := geometricEquationRing_nontrivial (k := k) L E
  have : Nontrivial (Z) := (eqv).symm.toEquiv.nontrivial
  have := multiplierRing_nontrivial (S) (r)
  have := multiplierChartZero_noetherian (L := L) h (F)
  have := multiplierChartGround_finiteType (L := L) h
  have : IsIso (CommRingCat.ofHom (eqv).toRingHom) := (ConcreteCategory.isIso_iff_bijective _).mpr (eqv).bijective
  exact additivePresentationRank ι ψ L odd nt Ω (S) (v) (r) (a) (b) C (w) (s)
    (finiteChartMap_over L E h unit) (finiteChartMap L E h unit) (Spec.map_comp _ _).symm
    (rawCoordinate E j) (finiteChartMap_coordinate L E h unit j) d jx

include odd nt unit in
theorem finiteModel_signedMultiplierRank (d : ℕ) (jx : CompactificationOf (Over.mk ((π) ≫ (g))))
    (i : Fin m) (eq : (X i : P) = h) (et₀ : Algebra.Etale (Q) (KummerSign.Cover (rawCoordinate E i)))
    (et : Algebra.Etale (S) (KummerSign.Cover ((l) h))) :
    let N := (liftMod (S)).obj (KummerSign.signSheaf ((l) h) et (O))
    orderSystemRank ι ψ C.j d (((D (rawCoordinate E j)) ⋙ tensorCoefficientRight
      (KummerSign.signSheaf (rawCoordinate E i) et₀ (O))) ⋙ pb (w)) =
      multiplierCompactOrderRank ι ψ ((π) ≫ (g)) jx ((d:ℤ)+2*(r))
        ((Tx) ⋙ tensorRight ((etaleModuleInverseImage.{0,0} (O) (π)).obj N)) := by
  have : Nontrivial (B) := geometricEquationRing_nontrivial (k := k) L E
  have : Nontrivial (Z) := (eqv).symm.toEquiv.nontrivial
  have := multiplierRing_nontrivial (S) (r)
  have := multiplierChartZero_noetherian (L := L) h (F)
  have := multiplierChartGround_finiteType (L := L) h
  have : IsIso (CommRingCat.ofHom (eqv).toRingHom) := (ConcreteCategory.isIso_iff_bijective _).mpr (eqv).bijective
  exact signedPresentationRank ι ψ L odd nt Ω (S) (v) (r) (a) (b) C (w) (s)
    (finiteChartMap_over L E h unit) (finiteChartMap L E h unit) (Spec.map_comp _ _).symm
    (rawCoordinate E j) (finiteChartMap_coordinate L E h unit j) d jx ((l) h)
    (IsLocalization.Away.algebraMap_isUnit h) et (rawCoordinate E i) et₀
    ((finiteChartMap_coordinate L E h unit i).trans (congrArg (fun t ↦ (z) ((l) t)) eq))

end DimensionGrowth.BettiPhaseGraph
