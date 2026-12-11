/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiEquationCoefficientDescent
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiTraceCoordinateTower
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderCoordinateRanks
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderFractionField
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderLevelTensor
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderTraceCharacter

/-! The remaining estimate is on the geometric fibres of affine schemes
and coordinate twists specified over a common finite field of definition. -/
@[expose] public noncomputable section
open MvPolynomial AlgebraicGeometry CategoryTheory
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients KummerSign
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {m : ℕ}
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "geom" E:arg L:arg => Finset.image (MvPolynomial.map (algebraMap L Ω)) E

theorem compositeAlgebra_tower {K L B : Type} [CommRing K] [CommRing L] [CommRing B]
    [Algebra K L] [Algebra L B] :
    letI := ((algebraMap L B).comp (algebraMap K L)).toAlgebra
    @IsScalarTower K L B (inferInstance : Algebra K L).toSMul (inferInstance : Algebra L B).toSMul
      (inferInstance : Algebra K B).toSMul := by
  let := ((algebraMap L B).comp (algebraMap K L)).toAlgebra
  exact IsScalarTower.of_algebraMap_eq' rfl

/-- Compact cohomology on the geometric fibre with the integral character
order, rationalized over its finite two-adic coefficient field. Both coordinate towers are given by the order-valued
trace system on the field of definition; the signed system uses the sign
sheaf of the square-root cover over the same order. -/
def FiniteModelCoordinateBound (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra L (Alg k)] [IsScalarTower k L (Alg k)]
    (E : Finset (Poly L m))
    (H : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) : Prop :=
  ∀ [Nontrivial (equationRing E)],
    letI := ((algebraMap L (equationRing E)).comp (algebraMap k L)).toAlgebra
    letI := compositeAlgebra_tower (K := k) (L := L) (B := equationRing E)
    let f := Spec.map (CommRingCat.ofHom (equationDescentMap (k := k) L E))
    let O := ↥(characterOrder ι ψ)
    let pb := arithmeticPullback f (ModuleCat.{0} O)
    ∀ (C : TauCeti.Compactification (Spec.algebraMap Ω (equationRing (geom E L)))) (i : Fin m) (ds : Finset ℕ),
      let T := orderTraceDiagram ι ψ L (rawCoordinate E i)
      (∑ d ∈ ds, orderSystemRank ι ψ C.j d (T ⋙ pb)) ≤ H ∧
      ∀ (j : Fin m), IsUnit (rawCoordinate E j) → ∀ et : Algebra.Etale _ (Cover (rawCoordinate E j)),
        let signed := T ⋙ tensorCoefficientRight (signSheaf (rawCoordinate E j) et O)
        (∑ d ∈ ds, orderSystemRank ι ψ C.j d (signed ⋙ pb)) ≤ H

theorem equationCoordinateBound_of_finiteModel (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra L (Alg k)] [IsScalarTower k L (Alg k)]
    (E : Finset (Poly L m))
    (H : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
    (bound : FiniteModelCoordinateBound L E H ι ψ) : EquationCoordinateBound (geom E L) H ι ψ := by
  intro ne C i ds
  let : Nontrivial (equationRing E) := (equationDescentMap (k := k) L E).domain_nontrivial
  let := ((algebraMap L (equationRing E)).comp (algebraMap k L)).toAlgebra
  let := ((algebraMap Ω (equationRing (geom E L))).comp (algebraMap k Ω)).toAlgebra
  let := compositeAlgebra_tower (K := k) (L := L) (B := equationRing E)
  let pb := arithmeticPullback (Spec.map (CommRingCat.ofHom (equationDescentMap (k := k) L E))) (ModuleCat.{0} (Integral k))
  let f := Spec.map (CommRingCat.ofHom (equationDescentMap (k := k) L E))
  obtain ⟨add,sign⟩ := bound C i ds
  constructor
  · let cmp := Functor.isoWhiskerRight (traceCoordinateTowerIso (k := k) L (rawCoordinate E i) odd) pb ≪≫
      descendedAdditiveTower (k := k) L E i
    exact (Finset.sum_congr rfl fun d _ ↦ ((compactTowerRank_congr C.j cmp ι ψ d).symm.trans
      (compactTowerRank_of_orderSystem ι ψ C.j d _ _
        (pulledTraceOrderDiagramIso ι ψ L (rawCoordinate E i) f) odd))).trans_le add
  · intro j unit et'
    have downstairs : IsUnit (rawCoordinate E j) :=
      (equationDescentMap_isUnit (k := k) L E _).mp ((equationDescentMap_coordinate (k := k) L E j).symm ▸ unit)
    have two : IsUnit (2 : equationRing E) := by
      simpa only [map_ofNat] using (Ring.two_ne_zero odd).isUnit.map (algebraMap k (equationRing E))
    let et := (cover_finiteEtale _ downstairs two).1
    let cmp := Functor.isoWhiskerRight (traceSignedCoordinateTowerIso (k := k) L (rawCoordinate E i) (rawCoordinate E j) et odd) pb ≪≫
      descendedSignedTower (k := k) L E i j et et'
    exact (Finset.sum_congr rfl fun d _ ↦ ((compactTowerRank_congr C.j cmp ι ψ d).symm.trans
      (compactTowerRank_of_orderSystem ι ψ C.j d _ _
        (pulledSignedTraceOrderDiagramIso ι ψ L (rawCoordinate E i) (rawCoordinate E j) et odd f) odd))).trans_le
      (sign j downstairs et)

/-- The constant is independent of the field of definition and the coefficients. -/
def FiniteEquationCoordinateBound (m r e H : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) : Prop :=
  ∀ (L : IntermediateField k (Alg k)) [FiniteDimensional k L] [Fintype L],
    extendChar (E := L) ψ ≠ 1 → quadraticChar L ≠ 1 → ∀ (E : Finset (Poly L m)), E.card ≤ r → (∀ p ∈ E, p.totalDegree ≤ e) → FiniteModelCoordinateBound L E H ι ψ

theorem affineCoordinateBound_of_finiteEquations (m r e H : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (bound : FiniteEquationCoordinateBound m r e H ι ψ) :
    AffineEquationCoordinateBound m r e H ι ψ := by
  intro F count deg
  obtain ⟨L,_,_,E,back,card,deg'⟩ := finiteFieldOfEquations F deg
  let : Fintype L := Fintype.ofFinite L
  have oddL : ringChar L ≠ 2 := by rwa [← Algebra.ringChar_eq k L]
  rw [← back]
  intro ne C i ds
  exact equationCoordinateBound_of_finiteModel L E H ι ψ odd (bound L (descendedTraceCharacter_nontrivial ψ nt) (quadraticChar_ne_one oddL) E (card.trans_le count) deg') C i ds

end DimensionGrowth.BettiPhaseGraph

namespace DimensionGrowth
open BettiPhaseGraph EllipticArtinSchreier

/-- Bounded affine equations and coordinate coefficients over finite fields
suffice for the shared geometric BETTI claim. -/
theorem uniformBetti_of_finiteEquationCoordinateBounds (seed : EtaleData) (ι : Coeff →+* ℂ)
    (est : ∀ m r e, ∃ H p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] (ψ : AddChar k ℂ),
      p₀ < ringChar k → ringChar k ≠ 2 → ψ ≠ 1 → FiniteEquationCoordinateBound m r e H ι ψ) :
    Claim.uniformBetti ((seed.withBettiGraphRanks ι).withGeometricRanks ι) := by
  apply uniformBetti_of_reducedCoordinateBounds
  intro m r e
  obtain ⟨H,p₀,h⟩ := est m r e
  exact ⟨H,p₀,fun k _ _ ψ good odd nt ↦ reducedCoordinateBound_of_affineEquations m r e H ι ψ odd
    (affineCoordinateBound_of_finiteEquations m r e H ι ψ odd nt (h k ψ good odd nt))⟩

end DimensionGrowth
