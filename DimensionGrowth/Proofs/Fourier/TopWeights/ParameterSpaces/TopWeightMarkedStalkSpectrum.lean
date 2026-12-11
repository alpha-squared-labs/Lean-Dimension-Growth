/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightRelativeRowFrobenius
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightFiniteFieldStalk

/-! The top-weight multiset of the original phase at a finite-field
parameter is read on the geometric stalk of the family's own compact direct
image. Its Frobenius acts on the entire inverse system. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
open DimensionGrowth.Fourier BettiPhaseGraph BettiIncidenceBaseChange EtaleCompactSections EtaleLinearHom
  EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients KummerSign
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {k S E : Type} [Field k] [Fintype k] [CommRing S] [Algebra k S] [Field E] [Fintype E] {n : ℕ}
local notation "v₀" => ((0 : Fin 2).natAdd n)
local notation "w₀" => ((1 : Fin 2).natAdd n)
local notation "chart" => markedChartRing S (w₀)
local notation "Λ" => Integral k
local notation "π" => markedChartStructure S (w₀)
local notation "sp" u:arg => Spec.map (CommRingCat.ofHom u)
local notation "up" => sheafCompose (Spec (.of (chart))).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ))
variable [Nontrivial (markedChartRing S ((1 : Fin 2).natAdd n))]
    (T : OpenClosedCut (Spec (.of (Poly S (n+2)))))
    (et : Algebra.Etale (markedChartRing S ((1 : Fin 2).natAdd n)) (Cover (algebraMap (Poly S (n+2))
      (markedChartRing S ((1 : Fin 2).natAdd n)) (X ((1 : Fin 2).natAdd n)))))
    (J : CompactificationOf (Over.mk (markedChartStructure S ((1 : Fin 2).natAdd n)))) (s : S →+* E) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (p q : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^q)
local notation "rows" i:arg => (selectedMarkedCoordinateDiagram (k:=k) (v₀) (w₀) T et ⋙ (up)) ⋙
  lowerShriekHomology (Λ) (π) J (i:ℤ)
local notation "Fr" => geometricFrobeniusStalkFunctor (ModuleCat.{1} (Λ)) (Alg E) p q card (sp s)

/-- Closed-point operator on the stalk after applying the relative compact
direct image. Every coefficient reduction is present at specialization. -/
@[expose] def relativeMarkedStalkRoots (i : ℕ) : Multiset ℂ :=
  compactFrobeniusRoots ι ψ (Functor.whiskerLeft (rows i) (Fr))

/-- The stalk operator and the compact operator on the cartesian fibre
have identical spectra in each degree, including zero-dimensional modules. -/
theorem relativeMarkedStalkRoots_eq_fibre (i : ℕ) :
    relativeMarkedStalkRoots T et J s ι ψ p q card i = relativeMarkedFibreRoots T et J s ι ψ p q card i := by
  obtain ⟨e,comm⟩ := parameterStalk_compactFrobenius (Λ) (Ω:=Alg E) p q card (sp s)
  apply Eq.trans _ (relativeMarkedRowRoots_eq_fibre T et J s ι ψ p q card i)
  exact compactFrobeniusRoots_iso ι ψ _ _ (Functor.isoWhiskerLeft (rows i) e)
    (NatTrans.ext (funext fun m ↦ NatTrans.congr_app comm ((rows i).obj m)))

variable [Algebra k E] [Algebra E (Alg k)] [IsScalarTower k E (Alg k)]
    {m b : ℕ} (A : Phase k m n) (u : Vec E m)
local notation "t" => extendVec (algebraMap E (Alg k)) u
variable (base : ∀ c, s (algebraMap k S c) = algebraMap k E c)
    (tree : T.pull (Spec.map (CommRingCat.ofHom (MvPolynomial.map s))) =
      canonicalSupportCut E (graph (A.domain (extendVec (algebraMap E (Alg k)) u))
        (A.value (extendVec (algebraMap E (Alg k)) u)) (A.unit (extendVec (algebraMap E (Alg k)) u))) ((n+2)+1))
    (raw : EtaleData)
local notation "σ" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
include base tree in
/-- In the last surviving degree the geometric stalk of the arithmetic
direct image gives the original top-weight roots with their multiplicities. -/
theorem arithmeticSeed_topRoots_relativeStalk (odd : ringChar k ≠ 2) (desc : A.definedOver)
    (size : A.bounded b) (nt : ψ ≠ 1) (hp : 2 ≠ p) {i : ℕ} (hi : i ≤ 2*n)
    (cut : ∀ j > i, (((σ).withBettiGraphRanks ι).withGeometricRanks ι).rank A ψ (t) j = 0) :
    ((σ).eigenvalues A ψ (IsScalarTower.toAlgHom k E (Alg k)) u i).filter
      (fun z ↦ ‖z‖ = (residueSize E)^((i:ℝ)/2)) =
      (relativeMarkedStalkRoots T et J s ι ψ p q card i).filter
        (fun z ↦ ‖z‖ = (residueSize E)^((i:ℝ)/2)) := by
  rw [relativeMarkedStalkRoots_eq_fibre]
  exact arithmeticSeed_topRoots_relativeFibre A u T et J s ι ψ p q card base tree raw odd desc size nt hp hi cut

end DimensionGrowth.Deligne
