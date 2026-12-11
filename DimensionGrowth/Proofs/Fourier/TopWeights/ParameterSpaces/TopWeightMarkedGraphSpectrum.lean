/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightMarkedClosureRestriction
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightReducedGraphTopRoots

/-! On the entire marked affine chart the arithmetic signed selector
has the same compact Frobenius as its restriction to the reduced graph. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph BettiIncidenceBaseChange EtaleCompactSections EtaleLinearHom EllipticArtinSchreier
  ArtinSchreierTwist.FiniteCoefficients KummerSign
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 700000

section Diagram
variable {k R : Type} [Field k] [Fintype k] [CommRing R] [Algebra k R] {m : ℕ} (v w : Fin m)
    [Nontrivial (markedChartRing R w)] (T : OpenClosedCut (Spec (.of (Poly R m))))
    (et : Algebra.Etale (markedChartRing R w) (Cover (algebraMap (Poly R m) (markedChartRing R w) (X w))))
local notation "C₀" => markedChartRing R w
local notation "coord" j:arg => algebraMap (Poly R m) (C₀) (X j)

/-- The two graph coordinates and the prescribed relative selector,
as one integral diagram on the marked open over R. -/
@[expose] def selectedMarkedCoordinateDiagram : ℕᵒᵖ ⥤ ModSheaf (Spec (.of (C₀))) (Integral k) :=
  letI := ((algebraMap R (C₀)).comp (algebraMap k R)).toAlgebra
  signedTower (k:=k) (coord v) (coord w) et ⋙ (T.pull (markedChartOpen R w)).selector (Integral k)
end Diagram

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E] [Algebra E (Alg k)]
    [IsScalarTower k E (Alg k)] {p n b : ℕ} (A : Phase k p n) (u : Vec E p)
local notation "t" => extendVec (algebraMap E (Alg k)) u
local notation "G" => graph (A.domain (t)) (A.value (t)) (A.unit (t))
local notation "I₀" => supportEquationIdeal E (G)
local notation "v₀" => ((0 : Fin 2).natAdd n)
local notation "w₀" => ((1 : Fin 2).natAdd n)
local notation "Q₀" => (X (w₀) : Poly E (n+2))
local notation "C₀" => markedChartRing E (w₀)
local notation "B₀" => Localization.Away (Ideal.Quotient.mk (I₀) (Q₀))
local notation "coord" j:arg => algebraMap (Poly E (n+2)) (C₀) (X j)
local notation "Λ" => Integral k
local notation "up" S:arg => sheafCompose (Scheme.smallEtaleTopology (Spec (.of S))) (ModuleCat.uliftFunctor.{1,0} (Λ))
local notation "T" => canonicalSupportCut E (G) ((n+2)+1)
local notation "f" => markedChartStructure E (w₀)
local instance markedDomain : IsDomain (C₀) := Localization.Away.isDomain (X_ne_zero (w₀))

variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (et : Algebra.Etale (markedChartRing E ((1 : Fin 2).natAdd n)) (Cover (algebraMap (Poly E (n+2))
      (markedChartRing E ((1 : Fin 2).natAdd n)) (X ((1 : Fin 2).natAdd n)))))
    (J : CompactificationOf (Over.mk (markedChartStructure E ((1 : Fin 2).natAdd n))))
    (prime q : ℕ) [Fact prime.Prime] [CharP E prime] (card : Fintype.card E = prime^q)

/-- Compact Frobenius on the actual arithmetic marked open before
restricting to any equations of the graph. -/
@[expose] def arithmeticMarkedGraphRoots (i : ℕ) : Multiset ℂ :=
  compactFrobeniusRoots ι ψ (Functor.whiskerLeft ((selectedMarkedCoordinateDiagram (k:=k) (v₀) (w₀) (T) et) ⋙ (up (C₀)))
    (compactSupportSheafFrobenius (Λ) (f) J (Alg E) prime q card (i:ℤ)))
local notation "roots" => arithmeticMarkedGraphRoots A u ι ψ et J prime q card

variable (odd : ringChar k ≠ 2)

omit [IsScalarTower k E (Alg k)] in
/-- Restricting the same compactification once gives, in all degrees,
identical Frobenius spectra on the ambient and reduced unit charts. -/
theorem arithmeticMarkedGraphRoots_restrict [Nontrivial (Localization.Away (Ideal.Quotient.mk
    (supportEquationIdeal E (graph (A.domain (extendVec (algebraMap E (Alg k)) u))
      (A.value (extendVec (algebraMap E (Alg k)) u)) (A.unit (extendVec (algebraMap E (Alg k)) u))))
        (X ((1 : Fin 2).natAdd n))))] :
    ∃ L : CompactificationOf (Over.mk (Spec.algebraMap E (B₀))), ∀ i : ℕ,
      (roots) i = arithmeticGraphCompactRoots A u ι ψ odd (I₀) L prime q card i := by
  let φ := Ideal.Quotient.mk (I₀)
  let h := principalChartMap φ (Q₀) (φ (Q₀)) rfl
  let z := Spec.map (CommRingCat.ofHom h)
  let a := markedChartOpen E (w₀)
  let a' := Spec.map (CommRingCat.ofHom (localizedPolynomialMap (I₀) (Q₀)))
  let O := a ⁻¹ᵁ supportExterior E (G)
  have : IsClosedImmersion z := markedGraphIdeal_closed (G) (w₀)
  have : Algebra.FiniteType E (B₀) := Algebra.FiniteType.trans (S:=Poly E (n+2) ⧸ (I₀)) inferInstance inferInstance
  have : IsNoetherianRing (B₀) := Algebra.FiniteType.isNoetherianRing E (B₀)
  have : IsNoetherian (Spec (.of (B₀))) := isNoetherian_Spec.mpr inferInstance
  let := ((algebraMap E (C₀)).comp (algebraMap k E)).toAlgebra
  let := ((algebraMap E (B₀)).comp (algebraMap k E)).toAlgebra
  let D := signedTower (k:=k) (coord (v₀)) (coord (w₀)) et
  let D' := polynomialChartSignedTower (k:=k) (X (v₀)) (Q₀) odd (I₀)
  have base (c : k) : h (algebraMap k (C₀) c) = algebraMap k (B₀) c :=
    principalChartMap_apply φ (Q₀) (φ (Q₀)) rfl (C (algebraMap k E c))
  let compare : D ⋙ arithmeticPullback z (ModuleCat.{0} (Λ)) ≅ D' :=
    signedTower_baseChange (k:=k) h base _ _ _ _ (principalChartMap_apply φ _ _ rfl (X (v₀)))
      (principalChartMap_apply φ _ _ rfl (Q₀)) et _
  have comm : z ≫ a = a' := (principalChartMap_isPullback φ (Q₀) _ rfl).w.trans (Spec.map_comp ..).symm
  have tree : ((T).pull a).pull z = (T).pull a' := by rw [OpenClosedCut.pull_comp,comm]
  have res : ∃ L : CompactificationOf (Over.mk (z ≫ (f))), ∀ i : ℕ, (roots) i =
      compactFrobeniusRoots ι ψ (Functor.whiskerLeft ((D' ⋙ ((T).pull a').selector (Λ)) ⋙ (up (B₀)))
        (compactSupportSheafFrobenius (Λ) (z ≫ (f)) L (Alg E) prime q card (i:ℤ))) := by
    refine ⟨J.restrictClosed z,fun i ↦ ?_⟩
    have eq := supportedClosedChart_roots ι ψ (f) J prime q card O z (markedGraphIdeal_complement (G) (w₀))
      D D' compare ((T).pull a) (canonicalMarkedCut_offExterior (G) (w₀) (n+2)) (i:ℤ)
    rwa [tree] at eq
  rwa [show z ≫ (f) = Spec.algebraMap E (B₀) from markedGraphIdeal_structure (G) (w₀)] at res

end DimensionGrowth.Deligne
