/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneTranslatedUnitChart
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedFibreTwistTrace
import Mathlib.RingTheory.Jacobson.Ring
import TauCeti.RingTheory.KrullDimension.Integral
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

/-! Arithmetic Frobenius and deck operators on a closed polynomial phase
fibre over the specified extension. Nonvanishing of its Kummer function
at all geometric points makes it a unit in the original quotient. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The unit test uses all geometric points over the specified embedding
of the coefficient field and works for a nonreduced finite-type algebra. -/
theorem isUnit_of_geometricValues {E Ω R : Type} [Field E] [Field Ω] [IsAlgClosed Ω]
    [CommRing R] [Algebra E R] [Algebra.FiniteType E R] [Algebra E Ω] (s : R)
    (nz : ∀ x : R →ₐ[E] Ω, x s ≠ 0) : IsUnit s := by
  by_contra nonunit
  obtain ⟨M,maximal,hs⟩ := exists_max_ideal_of_mem_nonunits nonunit
  let : Field (R ⧸ M) := Ideal.Quotient.field M
  have : Module.Finite E (R ⧸ M) := finite_of_finite_type_of_isJacobsonRing E _
  let x : (R ⧸ M) →ₐ[E] Ω := IsAlgClosed.lift
  exact nz (x.comp (Ideal.Quotient.mkₐ E M)) ((congrArg x (Ideal.Quotient.eq_zero_iff_mem.mpr hs)).trans (map_zero x))

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    (j : E →ₐ[k] Alg k)
local notation "g₀" => phaseDeckCoordinates k (1 : PhaseDeck k)

/-- At the identity translation the original roots are already arithmetic
coordinates, with no additive shift and no quadratic rescaling. -/
def identityDeckCoordinates : DeckTwistCoordinates j (g₀) where
  additive := 0
  square := 1
  offset := 0
  scale := 1
  nonzero := one_ne_zero
  additiveMove := by change _ = 0 + algebraMap k (Alg k) 0; simp
  squareMove := by change _ = (1 : Alg k)*1; simp
  offset_eq := by simp
  scale_eq := by simp

variable {R : Type} [CommRing R] [Algebra E R] (r s : R)

def identityCoverRationalPoints :
    (deckPairRing k r s →ₐ[E] E) ≃
      Σ x : R →ₐ[E] E, {v : E // v^Fintype.card k-v = x r} × {w : E // w^2 = x s} := by
  let D := identityDeckCoordinates j
  let P (a b : R) := (deckPairRing k a b →ₐ[E] E)
  have leq : r-algebraMap E R D.offset = r := by change r-algebraMap E R 0 = r; simp
  have req : algebraMap E R D.scale⁻¹*s = s := by change algebraMap E R (1 : E)⁻¹*s = s; simp
  let eq := congrArg₂ P leq req
  refine (Equiv.cast eq.symm).trans ?_
  simpa only [D,identityDeckCoordinates,sub_zero,one_mul] using affineDeckTwistPointsEquiv j (g₀) D r s

variable {m n : ℕ} (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
    (I : Ideal (Poly E n)) (P Q : Poly E n)
local notation "t" => extendVec j.toRingHom z
local notation "R₀" => Poly E n ⧸ I
local notation "π" => Ideal.Quotient.mkₐ E I
local notation "evalJ" x:arg => eval₂Hom j.toRingHom x

omit [Fintype k] [Fintype E] in
/-- The fibre equations give a nonzero quotient, and the unit function
is invertible in that quotient, including on a nonreduced presentation. -/
theorem closedFibre_unitData {b : ℕ} (size : A.bounded b) (pt : (A.domain (t)).Nonempty)
    (cut : ∀ y : Vec (Alg k) n, y ∈ A.domain (t) ↔ ∀ f ∈ I, (evalJ y) f = 0)
    (values : ∀ y ∈ A.domain (t), (evalJ y) P = A.value (t) y ∧ (evalJ y) Q = A.unit (t) y) : Nontrivial (R₀) ∧ IsUnit ((π) Q) := by
  let := j.toRingHom.toAlgebra
  obtain ⟨y,hy⟩ := pt
  let xy : (R₀) →ₐ[E] Alg k := Ideal.Quotient.liftₐ I (aeval y) ((cut y).mp hy)
  have : Nontrivial (R₀) := xy.toRingHom.domain_nontrivial
  have unit : IsUnit ((π) Q) := by
    apply isUnit_of_geometricValues (E := E) (Ω := Alg k)
    intro x
    let y := fun i ↦ x ((π) (X i))
    have val (f : Poly E n) : x ((π) f) = (evalJ y) f := DFunLike.congr_fun (aeval_unique (x.comp (π))) f
    have mem := (cut y).mpr (fun f hf ↦ (val f).symm.trans ((congrArg x (Ideal.Quotient.eq_zero_iff_mem.mpr hf)).trans (map_zero x)))
    rw [val,(values y mem).2]
    exact phaseFibre_unit_ne_zero j A z size ⟨y,mem⟩
  exact ⟨inferInstance,unit⟩

/-- The specified cohomology operators of an arithmetic polynomial
presentation of the original closed fibre. -/
def closedFibrePolynomialOperators {b : ℕ} (size : A.bounded b) (pt : (A.domain (t)).Nonempty)
    (cut : ∀ y : Vec (Alg k) n, y ∈ A.domain (t) ↔ ∀ f ∈ I, (evalJ y) f = 0)
    (values : ∀ y ∈ A.domain (t), (evalJ y) P = A.value (t) y ∧ (evalJ y) Q = A.unit (t) y)
    (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e) (hp : 2 ≠ p)
    (ι : ℚ_[2] →+* ℂ) : PhaseDeckOperators k := by
  have data := closedFibre_unitData j A z I P Q size pt cut values
  have := data.1
  have : NeZero (2 : E) := ⟨Ring.two_ne_zero ((ringChar.eq E p) ▸ hp.symm)⟩
  exact affineUnitDeckOperators k E ((π) P) ((π) Q) data.2 p e card hp ι

theorem closedFibrePolynomialOperators_spec {b : ℕ} (size : A.bounded b) (pt : (A.domain (t)).Nonempty)
    (cut : ∀ y : Vec (Alg k) n, y ∈ A.domain (t) ↔ ∀ f ∈ I, (evalJ y) f = 0)
    (values : ∀ y ∈ A.domain (t), (evalJ y) P = A.value (t) y ∧ (evalJ y) Q = A.unit (t) y)
    (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e) (hp : 2 ≠ p)
    (ι : ℚ_[2] →+* ℂ) :
    let D := closedFibrePolynomialOperators j A z I P Q size pt cut values p e card hp ι
    (∀ i α, (D.frobenius i).charpoly.IsRoot α → CompactWeightSource E ι i α) ∧
    (∀ (ψ : AddChar k ℂ) i α, α ∈ D.signedSpectrum ψ i →
      ∃ w : ℤ, w ≤ i ∧ IsAlgebraic ℚ α ∧ ‖α‖ = (Fintype.card E : ℝ)^((w : ℝ)/2)) ∧
    ∀ g : PhaseDeck k, (Nat.card (phaseTranslatedLifts j A desc z (phaseDeckCoordinates k g)) : ℂ) =
      ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i * LinearMap.trace ℂ _ (D.action i g ∘ₗ D.frobenius i) := by
  have data := closedFibre_unitData j A z I P Q size pt cut values
  have := data.1
  let unit := data.2
  have : NeZero (2 : E) := ⟨Ring.two_ne_zero ((ringChar.eq E p) ▸ hp.symm)⟩
  let := j.toRingHom.toAlgebra
  let r := (π) P
  let s := (π) Q
  let D := affineUnitDeckOperators k E r s unit p e card hp ι
  obtain ⟨source,weight,count⟩ := unitChart_allTranslatedTraces k E r s unit j p e card hp ι
  refine ⟨source,weight,?_⟩
  intro g
  let coordinates := deckTwistCoordinates j (phaseDeckCoordinates k g)
  have dim : ringKrullDim (R₀) ≤ n := (ringKrullDim_quotient_le I).trans (by
    simp [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field])
  have ev (y : Vec E n) (f : Poly E n) : j (eval y f) = (evalJ (extendVec j.toRingHom y)) f :=
    map_eval₂Hom (RingHom.id E) y j.toRingHom f
  have rc (y : Vec E n) : extendVec j.toRingHom y ∈ A.domain (t) ↔ ∀ f ∈ I, eval y f = 0 :=
    (cut (extendVec j.toRingHom y)).trans (forall₂_congr fun f _ ↦ by rw [← ev]; exact map_eq_zero_iff j j.injective)
  let h := closedFibre_twistEquiv j A desc z I P Q rc (fun y ↦ by
    simpa only [ev] using values (extendVec j.toRingHom y.val) y.property) (phaseDeckCoordinates k g) coordinates
  rw [← Nat.card_congr h]
  exact count g coordinates n dim

/-- A nonempty closed polynomial fibre has one actual complex of deck
operators furnishing the weight sources and realizing all terms
of its translated trace formula in degrees at most twice the ambient dimension. -/
theorem closedFibre_allTracesAndWeights {b : ℕ} (size : A.bounded b) (pt : (A.domain (t)).Nonempty)
    (cut : ∀ y : Vec (Alg k) n, y ∈ A.domain (t) ↔ ∀ f ∈ I, (evalJ y) f = 0)
    (values : ∀ y ∈ A.domain (t), (evalJ y) P = A.value (t) y ∧ (evalJ y) Q = A.unit (t) y)
    (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e) (hp : 2 ≠ p)
    (ι : ℚ_[2] →+* ℂ) :
    ∃ D : PhaseDeckOperators k,
      (∀ i α, (D.frobenius i).charpoly.IsRoot α → CompactWeightSource E ι i α) ∧
      (∀ (ψ : AddChar k ℂ) i α, α ∈ D.signedSpectrum ψ i →
        ∃ w : ℤ, w ≤ i ∧ IsAlgebraic ℚ α ∧ ‖α‖ = (Fintype.card E : ℝ)^((w : ℝ)/2)) ∧
      ∀ g : PhaseDeck k, (Nat.card (phaseTranslatedLifts j A desc z (phaseDeckCoordinates k g)) : ℂ) =
        ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i * LinearMap.trace ℂ _ (D.action i g ∘ₗ D.frobenius i) := by
  exact ⟨_,closedFibrePolynomialOperators_spec j A desc z I P Q size pt cut values p e card hp ι⟩

/-- A nonempty closed polynomial fibre has one actual complex of deck
operators furnishing the weight sources and realizing the identity term
of its translated trace formula in degrees at most twice the ambient dimension. -/
theorem closedFibre_identityAndWeights {b : ℕ} (size : A.bounded b) (pt : (A.domain (t)).Nonempty)
    (cut : ∀ y : Vec (Alg k) n, y ∈ A.domain (t) ↔ ∀ f ∈ I, (evalJ y) f = 0)
    (values : ∀ y ∈ A.domain (t), (evalJ y) P = A.value (t) y ∧ (evalJ y) Q = A.unit (t) y)
    (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e) (hp : 2 ≠ p)
    (ι : ℚ_[2] →+* ℂ) :
    ∃ D : PhaseDeckOperators k,
      (∀ i α, (D.frobenius i).charpoly.IsRoot α → CompactWeightSource E ι i α) ∧
      (∀ (ψ : AddChar k ℂ) i α, α ∈ D.signedSpectrum ψ i →
        ∃ w : ℤ, w ≤ i ∧ IsAlgebraic ℚ α ∧ ‖α‖ = (Fintype.card E : ℝ)^((w : ℝ)/2)) ∧
      (Nat.card (phaseTranslatedLifts j A desc z (g₀)) : ℂ) =
        ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i * LinearMap.trace ℂ _ (D.action i 1 ∘ₗ D.frobenius i) := by
  obtain ⟨D,source,weight,count⟩ := closedFibre_allTracesAndWeights j A desc z I P Q size pt cut values p e card hp ι
  exact ⟨D,source,weight,count 1⟩

include desc in
/-- The original weighted point sum for every character, with the weights of
its spectrum on the same arithmetic operator system. -/
theorem closedFibre_signedTraceAndWeights {b : ℕ} (size : A.bounded b) (pt : (A.domain (t)).Nonempty)
    (cut : ∀ y : Vec (Alg k) n, y ∈ A.domain (t) ↔ ∀ f ∈ I, (evalJ y) f = 0)
    (values : ∀ y ∈ A.domain (t), (evalJ y) P = A.value (t) y ∧ (evalJ y) Q = A.unit (t) y)
    (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e) (hp : 2 ≠ p)
    (ι : ℚ_[2] →+* ℂ) :
    ∃ D : PhaseDeckOperators k, ∀ ψ : AddChar k ℂ,
      (extensionSum A j ψ z = ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i * (D.signedSpectrum ψ i).sum) ∧
      ∀ i α, α ∈ D.signedSpectrum ψ i → ∃ w : ℤ, w ≤ i ∧ IsAlgebraic ℚ α ∧
        ‖α‖ = (Fintype.card E : ℝ)^((w : ℝ)/2) := by
  obtain ⟨D,_,weight,count⟩ := closedFibre_allTracesAndWeights j A desc z I P Q size pt cut values p e card hp ι
  have : CharP k p := (algebraMap k E).charP (algebraMap k E).injective p
  have odd : ringChar k ≠ 2 := by
    rw [ringChar.eq k p]
    exact hp.symm
  exact ⟨D,fun ψ ↦ ⟨D.signedSpectrum_trace j A desc z ψ odd size count,weight ψ⟩⟩

end DimensionGrowth.Deligne
