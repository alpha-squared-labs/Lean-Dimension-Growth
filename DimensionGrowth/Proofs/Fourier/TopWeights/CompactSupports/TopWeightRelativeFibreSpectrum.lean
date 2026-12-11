/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightMarkedRelativeRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightMarkedGraphTopRoots

/-! The compact Frobenius on an actual cartesian arithmetic fibre of
the relative marked diagram, with the compactification pulled back from
the family. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open DimensionGrowth.Fourier BettiPhaseGraph BettiIncidenceBaseChange EtaleCompactSections EtaleLinearHom
  EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients KummerSign
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {k S E : Type} [Field k] [Fintype k] [CommRing S] [Algebra k S] [Field E] [Fintype E]
    [Algebra k E] [Algebra E (Alg k)] [IsScalarTower k E (Alg k)] {p n b : ℕ} (A : Phase k p n) (u : Vec E p)
local notation "v₀" => ((0 : Fin 2).natAdd n)
local notation "w₀" => ((1 : Fin 2).natAdd n)
local notation "t" => extendVec (algebraMap E (Alg k)) u
local notation "G" => graph (A.domain (t)) (A.value (t)) (A.unit (t))
local notation "chart" F:arg => markedChartRing F (w₀)
local notation "coord" F:arg j:arg => algebraMap (Poly F (n+2)) (chart F) (X j)
local notation "Λ" => Integral k
local notation "π" F:arg => markedChartStructure F (w₀)
local notation "sp" g:arg => Spec.map (CommRingCat.ofHom g)
local notation "up" F:arg => sheafCompose (Spec (.of (chart F))).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ))
variable [Nontrivial (markedChartRing S ((1 : Fin 2).natAdd n))]
    (T : OpenClosedCut (Spec (.of (Poly S (n+2)))))
    (et : Algebra.Etale (markedChartRing S ((1 : Fin 2).natAdd n)) (Cover (algebraMap (Poly S (n+2))
      (markedChartRing S ((1 : Fin 2).natAdd n)) (X ((1 : Fin 2).natAdd n)))))
    (J : CompactificationOf (Over.mk (markedChartStructure S ((1 : Fin 2).natAdd n))))
    (φ : S →+* E) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (prime q : ℕ) [Fact prime.Prime] [CharP E prime] (card : Fintype.card E = prime^q)
local notation "sq" => markedChartBaseChange_isPullback (w₀) φ
local notation "α" => markedChartBaseChange (w₀) φ
local notation "D" => selectedMarkedCoordinateDiagram (k:=k) (v₀) (w₀) T et

/-- Use the given relative coefficient tower, restrict it to the actual
cartesian fibre over E, and take Frobenius in the induced compactification. -/
@[expose] def relativeMarkedFibreRoots (i : ℕ) : Multiset ℂ :=
  compactFrobeniusRoots ι ψ (Functor.whiskerLeft (((D) ⋙ (up S)) ⋙ etaleModuleInverseImage.{0,0} (Λ) (sp (α)))
    (compactSupportSheafFrobenius (Λ) (π E) (J.baseChange (sq)) (Alg E) prime q card (i:ℤ)))

local notation "spec₀" => relativeMarkedFibreRoots T et J φ ι ψ prime q card
variable (base : ∀ c, φ (algebraMap k S c) = algebraMap k E c)
    (fibre : T.pull (Spec.map (CommRingCat.ofHom (MvPolynomial.map φ))) =
      canonicalSupportCut E (graph (A.domain (extendVec (algebraMap E (Alg k)) u))
        (A.value (extendVec (algebraMap E (Alg k)) u)) (A.unit (extendVec (algebraMap E (Alg k)) u))) ((n+2)+1))
variable (et' : Algebra.Etale (markedChartRing E ((1 : Fin 2).natAdd n)) (Cover (algebraMap (Poly E (n+2))
      (markedChartRing E ((1 : Fin 2).natAdd n)) (X ((1 : Fin 2).natAdd n)))))

include base fibre in
omit [IsScalarTower k E (Alg k)] in
theorem relativeMarkedFibreRoots_eq (i : ℕ) :
    (spec₀) i = arithmeticMarkedGraphRoots A u ι ψ et' (J.baseChange (sq)) prime q card i := by
  have : IsDomain (chart E) := Localization.Away.isDomain (X_ne_zero (w₀))
  have : IsNoetherianRing (chart E) := inferInstanceAs (IsNoetherianRing (Localization.Away _))
  have : IsNoetherian (Spec (.of (chart E))) := isNoetherian_Spec.mpr inferInstance
  let e := markedSignedTower_specializationIso (w₀) φ T (canonicalSupportCut E (G) ((n+2)+1)) base (v₀) et et' fibre
  exact roots_towerIso ι ψ (Ω:=Alg E) (π E) (J.baseChange (sq)) prime q card
    (Functor.isoWhiskerLeft (D) (liftedModuleInverseImage (Λ) (sp (α))) ≪≫ Functor.isoWhiskerRight e (up E)) (i:ℤ)

variable (raw : EtaleData)
local notation "σ₀" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
include base fibre in
/-- The highest-weight roots of the original phase are roots of the
cartesian fibre of the given arithmetic family, even if the fibre is empty. -/
theorem arithmeticSeed_topRoots_relativeFibre (odd : ringChar k ≠ 2) (desc : A.definedOver)
    (size : A.bounded b) (nt : ψ ≠ 1) (hp : 2 ≠ prime) {i : ℕ} (hi : i ≤ 2*n)
    (cut : ∀ j > i, (((σ₀).withBettiGraphRanks ι).withGeometricRanks ι).rank A ψ (t) j = 0) :
    ((σ₀).eigenvalues A ψ (IsScalarTower.toAlgHom k E (Alg k)) u i).filter
      (fun β ↦ ‖β‖ = (residueSize E)^((i:ℝ)/2)) =
      ((spec₀) i).filter (fun β ↦ ‖β‖ = (residueSize E)^((i:ℝ)/2)) := by
  have : IsDomain (chart E) := Localization.Away.isDomain (X_ne_zero (w₀))
  have unit : IsUnit (coord E (w₀)) := IsLocalization.Away.algebraMap_isUnit (S:=chart E) (X (w₀))
  have two : IsUnit (2 : chart E) := by
    simpa only [map_ofNat] using ((Ring.two_ne_zero odd).isUnit.map (algebraMap k E)).map (algebraMap E (chart E))
  let ét := (cover_finiteEtale (coord E (w₀)) unit two).1
  rw [relativeMarkedFibreRoots_eq A u T et J φ ι ψ prime q card base fibre ét]
  exact arithmeticSeed_topRoots_markedGraph A u ι ψ ét (J.baseChange (sq)) prime q card odd desc size hp raw nt hi cut

end DimensionGrowth.Deligne
