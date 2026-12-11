/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteModelMultiplierChart
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierAmbientPhase

/-! Katz's ambient bounds on affine space and the open where a single
coordinate is invertible suffice for the project's shared Betti estimate. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory MvPolynomial Stacks.EtaleCohomology
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel multiplierRing_nontrivial
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency true in
private theorem map_multiplierPhase {K F : Type} [Field K] [Field F] {m n : ℕ} (u : K →+* F)
    (a : Fin n → Poly K m) (j : Fin m) :
    MvPolynomial.map u (multiplierAmbientPhase a (X j)) =
      multiplierAmbientPhase (fun i ↦ MvPolynomial.map u (a i)) (X j) := by
  simp only [multiplierAmbientPhase, map_add, map_sum, map_mul, map_rename, map_X]

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra L (Alg k)] {m : ℕ}
local notation "Ω" => Alg k
local notation "O" => ↥(characterOrder ι ψ)
local notation "Polyₘ" => Poly Ω m
local notation "base" A:arg => Spec (CommRingCat.of A)
section Chart
variable (h : Poly (Alg k) m) {n : ℕ}
local notation "chart" => multiplierChartAlgebra (L := L) h
local notation "Aₙ" => ↥(multiplierRing (chart) n)
local notation "l" => algebraMap (Polyₘ) (Localization.Away h)
local notation "pr" => multiplierSpec (multiplierGround (chart) n)
local notation "g" => multiplierSpec (V := CommAlgCat.of L Ω) (W := chart) (multiplierChartGround (L := L) h)
local notation "up" A:arg => sheafCompose (base A).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "phase" p:arg => (orderTraceDiagram ι ψ L (multiplierAmbientEvaluation (chart) (l) (MvPolynomial.map (algebraMap L Ω) p)) ⋙ up (Aₙ))

/-- Bound on ordinary ambient polynomials, expressed in the original order
tower. For the application to the additive phase the chart is the whole space. -/
def AmbientAdditiveChartBound (D H : ℕ) : Prop :=
  ∀ [Nontrivial (chart)] (p : MvPolynomial (Fin n ⊕ Fin m) L), p.totalDegree ≤ D →
    ∃ jx : CompactificationOf (Over.mk ((pr) ≫ (g))), ∀ ds : Finset ℤ,
      ∑ q ∈ ds, multiplierCompactOrderRank ι ψ ((pr) ≫ (g)) jx q (phase p) ≤ H

/-- A single quadratic character on a coordinate principal open, using its
square-root cover and the integral tensor product even at precision one. -/
def AmbientSignedChartBound (D H : ℕ) : Prop :=
  ∀ [Nontrivial (chart)] (p : MvPolynomial (Fin n ⊕ Fin m) L), p.totalDegree ≤ D →
    ∃ jx : CompactificationOf (Over.mk ((pr) ≫ (g))),
      ∀ (et : Algebra.Etale (chart) (KummerSign.Cover ((l) h))) (ds : Finset ℤ),
        let N := (up (chart)).obj (KummerSign.signSheaf ((l) h) et (O))
        ∑ q ∈ ds, multiplierCompactOrderRank ι ψ ((pr) ≫ (g)) jx q
          ((phase p) ⋙ tensorRight ((etaleModuleInverseImage.{0,0} (O) (pr)).obj N)) ≤ H
end Chart

/-- The only varieties in the ambient input are affine space and a coordinate
principal open in affine space, with at most `r` extra variables. -/
def AmbientCoordinateBound (m r e H : ℕ) : Prop :=
  ∀ n ≤ r,
    AmbientAdditiveChartBound ι ψ L (m := m) (n := n) 1 (e+1) H ∧
    ∀ j : Fin m, AmbientSignedChartBound ι ψ L (n := n) (X j) (e+1) H

/-- Specialize the powers in Katz, Theorems 10 and 11, to an additive
polynomial of degree at most `e+1` and a single linear Kummer factor.
The bound for the equation model is uniform in the number of equations. -/
theorem ambientCoordinateBound_of_katzPowers (m r e : ℕ)
    (add : ∀ n ≤ r, AmbientAdditiveChartBound ι ψ L (m := m) (n := n) 1 (e+1)
      (3*(e+2)^(m+n)))
    (signed : ∀ n ≤ r, ∀ j : Fin m, AmbientSignedChartBound ι ψ L (n := n) (X j) (e+1)
      (3*(e+4)^(m+n))) : AmbientCoordinateBound ι ψ L m r e (3*(e+4)^(m+r)) := by
  intro n hn
  have exponent : (e+4)^(m+n) ≤ (e+4)^(m+r) :=
    Nat.pow_le_pow_right (by omega) (Nat.add_le_add_left hn m)
  constructor
  · intro _ p degree
    obtain ⟨jx, bound⟩ := add n hn p degree
    exact ⟨jx,fun ds ↦ (bound ds).trans (Nat.mul_le_mul_left 3
      ((Nat.pow_le_pow_left (by omega : e+2 ≤ e+4) _).trans exponent))⟩
  · intro j _ p degree
    obtain ⟨jx, bound⟩ := signed n hn j p degree
    exact ⟨jx,fun et ds ↦ (bound et ds).trans (Nat.mul_le_mul_left 3 exponent)⟩

private theorem sum_of_shifted_bound (r : ℕ) (F : ℕ → ℕ) (G : ℤ → ℕ) (H : ℕ)
    (shift : ∀ d, F d = G ((d:ℤ)+2*r)) (bound : ∀ ds : Finset ℤ, ∑ d ∈ ds, G d ≤ H) (ds : Finset ℕ) :
    ∑ d ∈ ds, F d ≤ H := by
  let j : ℕ ↪ ℤ := ⟨fun d ↦ (d:ℤ)+2*r,fun a b h ↦ by
    change (a:ℤ)+2*r = (b:ℤ)+2*r at h
    omega⟩
  simpa only [Finset.sum_map, Function.Embedding.coeFn_mk, j, ← shift] using bound (ds.map j)

variable [IsScalarTower k L (Alg k)] (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)

include odd nt in
theorem finiteModelCoordinateBound_of_ambient {r e H : ℕ} (E : Finset (Poly L m)) (card : E.card ≤ r)
    (degree : ∀ p ∈ E, p.totalDegree ≤ e) (bound : AmbientCoordinateBound ι ψ L m r e H) :
    FiniteModelCoordinateBound L E H ι ψ := by
  intro ne
  dsimp only
  intro C j ds
  let F := E.image (MvPolynomial.map (algebraMap L Ω))
  have lift (i : Fin F.card) : ∃ q ∈ E, MvPolynomial.map (algebraMap L Ω) q = multiplierEquationFamily F i :=
    Finset.mem_image.mp ((multiplierEquationIndices F).symm i).property
  choose q member mapped using lift
  let p := multiplierAmbientPhase q (X j)
  have map_p : MvPolynomial.map (algebraMap L Ω) p = multiplierAmbientPhase (multiplierEquationFamily F) (X j) := by
    exact (map_multiplierPhase (algebraMap L Ω) q j).trans
      (congrArg (fun a ↦ multiplierAmbientPhase a (X j)) (funext mapped))
  have deg : p.totalDegree ≤ e+1 :=
    (multiplierAmbientPhase_degree q (X j) e (fun i ↦ degree _ (member i))).trans (by simp)
  obtain ⟨add,signed⟩ := bound F.card ((Finset.card_image_le).trans card)
  have : Nontrivial (equationRing F) := geometricEquationRing_nontrivial (k := k) L E
  have nonemptyChart (h : Polyₘ) (u : IsUnit (Ideal.Quotient.mk (equationIdeal F) h)) :
      Nontrivial ↥(multiplierChartAlgebra (L := L) h) := by
    have := (multiplierChartZeroEquiv (L := L) h F u).symm.toEquiv.nontrivial
    exact (multiplierZeroMap F.card (multiplierChartAlgebra (L := L) h) (multiplierChartEquation h F)).toRingHom.domain_nontrivial
  constructor
  · have u : IsUnit (Ideal.Quotient.mk (equationIdeal F) 1) := by simp
    have := nonemptyChart 1 u
    obtain ⟨jx,hx⟩ := add p deg
    refine sum_of_shifted_bound F.card _ _ H (fun d ↦ ?_) hx ds
    simp only [map_p, multiplierAmbientEvaluation_phase]
    apply Eq.trans (finiteModel_additiveMultiplierRank ι ψ L E odd nt 1 u C j d jx)
    congr 1
  · intro i ui ei
    let h := (X i : Polyₘ)
    let S := multiplierChartAlgebra (L := L) h
    have u : IsUnit (rawCoordinate F i) := (equationDescentMap_coordinate (k := k) L E i) ▸
      ui.map (equationDescentMap (k := k) L E)
    have := nonemptyChart h u
    let uh := algebraMap (Polyₘ) (Localization.Away h) h
    have two : IsUnit (2 : S) := by simpa only [map_ofNat] using ((Ring.two_ne_zero odd).isUnit.map (algebraMap k L)).map (algebraMap L S)
    let et := (KummerSign.cover_finiteEtale uh (IsLocalization.Away.algebraMap_isUnit h) two).1
    obtain ⟨jx,hx⟩ := signed i p deg
    refine sum_of_shifted_bound F.card _ _ H (fun d ↦ ?_) (hx et) ds
    simp only [map_p, multiplierAmbientEvaluation_phase]
    apply Eq.trans (finiteModel_signedMultiplierRank ι ψ L E odd nt h u C j d jx i rfl ei et)
    congr 1
end DimensionGrowth.BettiPhaseGraph

namespace DimensionGrowth
open BettiPhaseGraph EllipticArtinSchreier

/-- The shared geometric BETTI claim follows from ambient polynomial rank
sums on affine space and its single-coordinate opens. -/
theorem uniformBetti_of_ambientCoordinateBounds (seed : EtaleData) (ι : Coeff →+* ℂ)
    (bound : ∀ m r e : ℕ, 0 < m → ∃ H p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] (ψ : AddChar k ℂ),
      p₀ < ringChar k → ringChar k ≠ 2 → ψ ≠ 1 →
      ∀ (L : IntermediateField k (Alg k)) [FiniteDimensional k L] [Fintype L],
        AmbientCoordinateBound ι ψ L m r e H) :
    Claim.uniformBetti ((seed.withBettiGraphRanks ι).withGeometricRanks ι) := by
  apply uniformBetti_of_finiteEquationCoordinateBounds
  intro m r e
  by_cases hm : m = 0
  · subst m
    refine ⟨0,0,?_⟩
    intro k _ _ ψ good odd nt L _ _ _ _ E card deg ne
    dsimp only
    intro C i
    exact Fin.elim0 i
  obtain ⟨H,p₀,h⟩ := bound m r e (Nat.pos_of_ne_zero hm)
  refine ⟨H,p₀,?_⟩
  intro k _ _ ψ good odd nt L _ _ _ _ E card deg
  exact finiteModelCoordinateBound_of_ambient ι ψ L odd nt E card deg (h k ψ good odd nt L)

end DimensionGrowth
