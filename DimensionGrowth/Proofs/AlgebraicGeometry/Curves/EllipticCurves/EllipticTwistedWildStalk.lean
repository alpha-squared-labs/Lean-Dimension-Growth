/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticValuationWild
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernaryEllipticTorsion
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.RingTheory.Valuation.Surjective
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Upper ramification on the actual Artin–Schreier twist of the elliptic
Tate dual. All finite-level valuations are restrictions of one prolongation
on the separable closure. -/

@[expose] public noncomputable section
open Module MeasureTheory
open scoped Classical WithZero Pointwise IntermediateField TensorProduct ENNReal
open TauCeti.IsLocalRing

namespace DimensionGrowth.EllipticArtinSchreier

open ArtinSchreierInfinity KloostermanPolynomialCover

variable {F E : Type} [Field F] [Field E] [Algebra F E]

/-- The upper filtration relative to a fixed valuation subring of a normal
extension, using the same finite restrictions as the absolute filtration. -/
def upperAt (F : Type) [Field F] {E : Type} [Field E] [Algebra F E]
    (O : ValuationSubring E) (u : ℝ) : Subgroup (Gal(E/F)) :=
  ⨅ D : FiniteGaloisIntermediateField F E,
    let P := O.comap (algebraMap D E)
    ((upperRamificationGroup (P.decompositionSubgroup F) P u).map
      (P.decompositionSubgroup F).subtype).comap (AlgEquiv.restrictNormalHom D)

/-- Any geometric place admits a prolongation to the chosen coefficient
field, by domination of the image of its valuation ring. -/
theorem existsProlongation (A : ValuationSubring F) :
    ∃ O : ValuationSubring E, O.comap (algebraMap F E) = A := by
  let f := algebraMap F E
  let h := f.comp A.subtype
  obtain ⟨O,mem,localHom⟩ := IsLocalRing.exists_factor_valuationRing h
  let B := O.comap f
  have inc : A ≤ B := fun x hx ↦ mem ⟨x,hx⟩
  let j := (f.comp B.subtype).codRestrict O.toSubring fun a ↦ a.property
  have dom : A.toLocalSubring ≤ B.toLocalSubring := by
    refine ⟨inc,⟨fun a unit ↦ ?_⟩⟩
    exact localHom.map_nonunit a (unit.map j)
  exact ⟨O,le_antisymm (A.isMax_toLocalSubring dom).1 inc⟩

/-- A prescribed local ring on a finite separable extension is the
localization at its own height-one centre on the integral closure. -/
private theorem normalizeAt [FiniteDimensional F E] [IsGalois F E]
    (v : Valuation F ℤᵐ⁰) (nv : Function.Surjective v) (P : ValuationSubring E)
    (above : P.comap (algebraMap F E) = v.valuationSubring) :
    ∃ w : Valuation E ℤᵐ⁰, Function.Surjective w ∧ w.valuationSubring = P := by
  let A := v.valuationSubring
  let _ : Nontrivial v.valueGroup := v.nontrivial_valueGroup_of_surjective nv
  let _ : IsDiscreteValuationRing A := v.valuationSubring_isDiscreteValuationRing
  let _ : Algebra A E := ((algebraMap F E).comp A.subtype).toAlgebra
  have : IsScalarTower A F E := IsScalarTower.of_algebraMap_eq' rfl
  let B := integralClosure A E
  let _ : IsDedekindDomain B := integralClosure.isDedekindDomain A F E
  let _ : IsFractionRing B E := integralClosure.isFractionRing_of_finite_extension F E
  have proper : P ≠ ⊤ := by
    rintro rfl
    exact (Valuation.valuationSubring_eq_top_iff v).mp above.symm (Valuation.isNontrivial_of_surjective nv)
  have : P.valuation.IsNontrivial := by
    by_contra h
    exact proper (P.eq_top_iff.mpr h)
  have contains : B.toSubring ≤ P.toSubring := by
    let _ : IsIntegrallyClosedIn P.toSubring E := inferInstanceAs (IsIntegrallyClosedIn P E)
    apply Subring.integralClosure_le_iff.mpr
    intro a
    change (a : F) ∈ P.comap (algebraMap F E)
    rw [above]
    exact a.property
  have integral (b : B) : P.valuation (algebraMap B E b) ≤ 1 :=
    (P.valuation_le_one_iff _).mpr (contains b.property)
  let j : B →+* P := (algebraMap B E).codRestrict P.toSubring fun b ↦ contains b.property
  let J := (IsLocalRing.maximalIdeal P).comap j
  have mem (a : B) : a ∈ J ↔ P.valuation (algebraMap B E a) < 1 :=
    (ValuationSubring.valuation_lt_one_iff P (j a))
  have nz : J ≠ ⊥ := by
    obtain ⟨y,ny,small⟩ := Valuation.IsNontrivial.exists_lt_one (v := P.valuation)
    obtain ⟨⟨a,b⟩,eq⟩ := IsLocalization.surj (nonZeroDivisors B) y
    refine (Submodule.ne_bot_iff _).mpr ⟨a,(mem a).mpr ?_,?_⟩
    · rw [← eq,map_mul]
      exact (mul_le_of_le_one_right' (integral b)).trans_lt small
    · rintro rfl
      exact ny ((IsLocalization.map_units E b).mul_left_eq_zero.mp (eq.trans (map_zero _)))
  let Q : IsDedekindDomain.HeightOneSpectrum B := ⟨J,Ideal.comap_isPrime j _,nz⟩
  refine ⟨Q.valuation E,Q.valuation_surjective E,?_⟩
  rw [← Q.valuationSubringAtPrime_eq_valuationSubring]
  apply ValuationSubring.eq_of_le_of_ne_top _ _ proper
  rintro _ ⟨a,s,hs,rfl⟩
  rw [← P.valuation_le_one_iff, map_mul, map_inv₀]
  have unit : P.valuation (algebraMap B E s) = 1 :=
    le_antisymm (integral s) (le_of_not_gt fun h ↦ hs ((mem s).mpr h))
  rw [unit,inv_one,mul_one]
  exact integral a

private theorem levelAbove (O : ValuationSubring E) (D : FiniteGaloisIntermediateField F E)
    (v : Valuation F ℤᵐ⁰) (above : O.comap (algebraMap F E) = v.valuationSubring) :
    (O.comap (algebraMap D E)).comap (algebraMap F D) = v.valuationSubring := by
  rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq, above]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

/-- All positive upper groups of the chosen geometric place act trivially
on the (untwisted) integral Tate module in characteristic greater than three. -/
theorem upperAt_fixesTate [CharP K p] (large : 3 < p) (W : WeierstrassCurve (RatFunc K))
    (v : Valuation (RatFunc K) ℤᵐ⁰) (nv : Function.Surjective v) (O : ValuationSubring (GenericPoint K))
    (above : O.comap (algebraMap (RatFunc K) (GenericPoint K)) = v.valuationSubring)
    {u : ℝ} (pos : 0 < u) {g : GeometricGroup K} (hg : g ∈ upperAt (RatFunc K) O u) :
    curveTateAction W g = 1 := by
  apply finitePImages_fixesTate large
  intro D
  let F := RatFunc K
  let P := O.comap (algebraMap D (GenericPoint K))
  obtain ⟨w,nw,place⟩ := normalizeAt v nv P (levelAbove O D v above)
  have : CharP D p := charP_of_injective_algebraMap (algebraMap K D).injective p
  refine ⟨_,lowerOne_isPGroup (F := F) (p := p) w nw,?_⟩
  have atD := Subgroup.mem_iInf.mp hg D
  change AlgEquiv.restrictNormalHom D.toIntermediateField g ∈
    (upperRamificationGroup (P.decompositionSubgroup F) P u).map (P.decompositionSubgroup F).subtype at atD
  rw [← place] at atD
  exact Subgroup.map_mono (by simpa only [ramificationGroup_def,show ((1:ℤ)+1).toNat = 1+1 by decide] using
    upperRamificationGroup_le_ramificationGroup_one (w.valuationSubring.decompositionSubgroup F) w.valuationSubring pos) atD

variable {k : Type} [Field k] [Fintype k] [Algebra k K]

private theorem finite_char {C : Type} [Field C] (ψ : AddChar k C) {z : GenericPoint K}
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) RatFunc.X)
    (v : Valuation (RatFunc K) ℤᵐ⁰) [v.IsTrivialOn K] (finite : ¬ v.IsEquiv (infinity K))
    (O : ValuationSubring (GenericPoint K))
    (above : O.comap (algebraMap (RatFunc K) (GenericPoint K)) = v.valuationSubring)
    {u : ℝ} (pos : 0 < u) {g : GeometricGroup K} (hg : g ∈ upperAt (RatFunc K) O u) :
    ArtinSchreierTwist.character ψ root g = 1 := by
  have hv : v RatFunc.X ≤ 1 := by
    simpa only [value, RatFunc.algebraMap_X] using polynomial_regular_away_infinity v finite Polynomial.X
  let F := RatFunc K
  let Ω := GenericPoint K
  let D := FiniteGaloisIntermediateField.adjoin F ({z} : Set Ω)
  let P := O.comap (algebraMap D Ω)
  let x : D := ⟨z,FiniteGaloisIntermediateField.subset_adjoin F _ (by simp)⟩
  have : IsScalarTower k D Ω := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k F Ω,IsScalarTower.algebraMap_apply k F D]
    rfl
  have small : x ^ Fintype.card k - x = algebraMap F D RatFunc.X := Subtype.ext root
  have atD := Subgroup.mem_iInf.mp hg D
  change AlgEquiv.restrictNormalHom D g ∈
    (upperRamificationGroup (P.decompositionSubgroup F) P u).map (P.decompositionSubgroup F).subtype at atD
  have leI : upperRamificationGroup (P.decompositionSubgroup F) P u ≤ P.inertiaSubgroup F := by
    rw [← ramificationGroup_zero_eq_inertiaSubgroup, ← upperRamificationGroup_zero]
    exact upperRamificationGroup_antitone _ _ pos.le
  have regular : P.valuation (algebraMap F D RatFunc.X) ≤ 1 := by
    rw [P.valuation_le_one_iff]
    change RatFunc.X ∈ P.comap (algebraMap F D)
    rw [levelAbove O D v above]
    exact hv
  have trueAtD : ArtinSchreierTwist.character ψ small (AlgEquiv.restrictNormalHom D g) = 1 := by
    apply ArtinSchreierTwist.inertia_le_character_ker ψ small P.valuation regular
    rw [P.valuationSubring_valuation]
    exact Subgroup.map_mono leI atD
  have same : ArtinSchreierTwist.translation root g =
      ArtinSchreierTwist.translation small (AlgEquiv.restrictNormalHom D g) := by
    apply Multiplicative.toAdd.injective
    apply (algebraMap k Ω).injective
    rw [ArtinSchreierTwist.translation_spec,IsScalarTower.algebraMap_apply k D Ω,
        ArtinSchreierTwist.translation_spec,map_sub]
    exact congrArg (fun b : Ω ↦ b - z) (AlgEquiv.restrictNormalHom_apply D.toIntermediateField g x).symm
  simpa only [ArtinSchreierTwist.character,MonoidHom.inv_apply,MonoidHom.comp_apply,← same] using trueAtD

variable [CharP k p] [Algebra (ZMod p) k]

include p in
/-- Beyond upper index one the original character is trivial at the
prescribed place at infinity. Its trace-coordinate quotient is cut out
inside the same separable closure, and the valuation is normalized there. -/
private theorem infinity_char {C : Type} [Field C] (ψ : AddChar k C) (nt : ψ ≠ 1) {z : GenericPoint K}
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) RatFunc.X)
    (O : ValuationSubring (GenericPoint K))
    (above : O.comap (algebraMap (RatFunc K) (GenericPoint K)) = (infinity K).valuationSubring)
    {u : ℝ} (high : 1 < u) {g : GeometricGroup K} (hg : g ∈ upperAt (RatFunc K) O u) :
    ArtinSchreierTwist.character ψ root g = 1 := by
  let F := RatFunc K
  let Ω := GenericPoint K
  let v := infinity K
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  obtain ⟨θ,h,_,nh,phase⟩ := finiteField_trace_factor (p := p) ψ nt
  let a : F := algebraMap k F h * RatFunc.X
  let y := traceRoot p h z
  let L := F⟮y⟯
  let ξ : L := IntermediateField.AdjoinSimple.gen F y
  have big : (ξ : Ω) ^ p - (ξ : Ω) = algebraMap F Ω a := traceRoot_equation h root
  have small : ξ ^ p - ξ = algebraMap F L a := Subtype.ext big
  have gen : F⟮ξ⟯ = ⊤ := by
    apply IntermediateField.map_injective L.val
    rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.map_top, IntermediateField.fieldRange_val]
    rfl
  have := TauCeti.ArtinSchreier.isSplittingField small gen
  have : FiniteDimensional F L := Polynomial.IsSplittingField.finiteDimensional L (Polynomial.X ^ p - Polynomial.X - Polynomial.C a)
  have := TauCeti.ArtinSchreier.isGalois small gen
  let D : FiniteGaloisIntermediateField F Ω := ⟨L⟩
  let P := O.comap (algebraMap D Ω)
  obtain ⟨w,nw,place⟩ := normalizeAt v infinity_surjective P (levelAbove O D v above)
  have restrictVal : (w.comap (algebraMap F D)).IsEquiv v := by
    apply (Valuation.isEquiv_iff_valuationSubring ..).mpr
    change w.valuationSubring.comap (algebraMap F D) = _
    rw [place]
    exact levelAbove O D v above
  have pole : v.ord a = -1 := by
    have nc : algebraMap k K h ≠ 0 := (map_ne_zero _).mpr nh
    rw [show a = RatFunc.C (algebraMap k K h) * RatFunc.X from congrArg (· * RatFunc.X) (IsScalarTower.algebraMap_apply k K F h)]
    simp [v,infinity,Valuation.ord_def,nc]
  have groups := lowerGroups v w infinity_surjective nw restrictVal small gen (m := 1) (by decide) (Nat.coprime_one_right p) pole
  have trivial := upperGroups_of_lowerGroups w groups u
  rw [ite_eq_right (by simpa only [Nat.cast_one] using high.not_ge)] at trivial
  have atD := Subgroup.mem_iInf.mp hg D
  change AlgEquiv.restrictNormalHom D g ∈
    (upperRamificationGroup (P.decompositionSubgroup F) P u).map (P.decompositionSubgroup F).subtype at atD
  rw [← place] at atD
  change AlgEquiv.restrictNormalHom D g ∈ upperGroup F w u at atD
  rw [trivial,Subgroup.mem_bot] at atD
  have eq := (character_traceRoot_of_factor ψ θ h phase root).trans (primeCharacter_restriction θ L inferInstance ξ big small)
  rw [eq,MonoidHom.comp_apply, show restriction L inferInstance g = 1 from atD, map_one]

private theorem twistedDual_one (W : WeierstrassCurve (RatFunc K)) (χ : GeometricGroup K →* Coeffˣ)
    (g : GeometricGroup K) (fixed : curveTateAction W g = 1) (trivial : χ g = 1) :
    coefficientTwist (extendIntegral (curveTateAction W)).dual χ g = 1 := by
  have inverse : curveTateAction W g⁻¹ = 1 := by
    have eq := map_mul (curveTateAction W) g g⁻¹
    rwa [mul_inv_cancel,map_one,fixed,one_mul,eq_comm] at eq
  change (χ g : Coeff) • (extendIntegral (curveTateAction W)).dual g = 1
  rw [trivial, Units.val_one, one_smul, Representation.dual_apply]
  change ((curveTateAction W g⁻¹).baseChange Coeff).dualMap = 1
  rw [inverse,LinearMap.baseChange_one]
  rfl

private theorem codim_zero_of_fixed {G V : Type*} [Group G] [AddCommGroup V] [Module Coeff V]
    (ρ : Representation Coeff G V) (I : Subgroup G) (fix : ∀ g ∈ I, ρ g = 1) :
    inertiaFixedCodim ρ I = 0 := by
  have fixed : Representation.invariants (ρ.comp I.subtype) = ⊤ := by
    apply top_unique
    intro x _ g
    change ρ (g : G) x = x
    rw [fix g g.property]
    rfl
  rw [inertiaFixedCodim,fixed,finrank_top,Nat.sub_self]

/-- The fixed-space codimension decreases along the upper filtration, so
the integrand used for the Swan conductor is measurable. -/
theorem upperAt_codim_measurable {V : Type} [AddCommGroup V] [Module Coeff V]
    [FiniteDimensional Coeff V] (O : ValuationSubring (GenericPoint K))
    (ρ : Representation Coeff (GeometricGroup K) V) :
    Measurable ((Set.Ioi (0:ℝ)).indicator (fun t ↦ (inertiaFixedCodim ρ (upperAt (RatFunc K) O t) : ℝ≥0∞))) := by
  apply Measurable.indicator _ measurableSet_Ioi
  apply Antitone.measurable
  intro u v huv
  have sub : upperAt (RatFunc K) O v ≤ upperAt (RatFunc K) O u :=
    iInf_mono fun _ ↦ Subgroup.comap_mono (Subgroup.map_mono (upperRamificationGroup_antitone _ _ huv))
  have inc : Representation.invariants (ρ.comp (upperAt (RatFunc K) O u).subtype) ≤
      Representation.invariants (ρ.comp (upperAt (RatFunc K) O v).subtype) :=
    fun _ h g ↦ h ⟨g.val,sub g.property⟩
  exact (Nat.cast_le (α := ℝ≥0∞)).mpr (Nat.sub_le_sub_left (Submodule.finrank_mono inc) (finrank Coeff V))

/-- Upper-numbering Swan integral on the geometric generic representation,
using Lebesgue measure in the upper index and the chosen prolongation. -/
def upperSwan (O : ValuationSubring (GenericPoint K)) {V : Type} [AddCommGroup V] [Module Coeff V]
    (ρ : Representation Coeff (GeometricGroup K) V) : ℝ≥0∞ :=
  ∫⁻ u : ℝ, (Set.Ioi (0:ℝ)).indicator (fun t ↦ (inertiaFixedCodim ρ (upperAt (RatFunc K) O t) : ℝ≥0∞)) u

omit [Algebra (ZMod p) k] in
/-- At any finite place the twist of the actual geometric Tate dual
has zero Swan conductor. -/
theorem twistedDual_swan_finite (large : 3 < p) (W : WeierstrassCurve (RatFunc K))
    (ψ : AddChar k Coeff) {z : GenericPoint K}
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) RatFunc.X)
    (v : Valuation (RatFunc K) ℤᵐ⁰) [v.IsTrivialOn K] (nv : Function.Surjective v)
    (finite : ¬ v.IsEquiv (infinity K)) (O : ValuationSubring (GenericPoint K))
    (above : O.comap (algebraMap (RatFunc K) (GenericPoint K)) = v.valuationSubring) :
    upperSwan O (coefficientTwist (extendIntegral (curveTateAction W)).dual (ArtinSchreierTwist.character ψ root)) = 0 := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  unfold upperSwan
  convert (lintegral_zero : (∫⁻ _ : ℝ, (0:ℝ≥0∞)) = 0) using 2
  funext u
  by_cases pos : 0 < u
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr pos),codim_zero_of_fixed, Nat.cast_zero]
    intro g hg
    exact twistedDual_one W _ g (upperAt_fixesTate large W v nv O above pos hg) (finite_char ψ root v finite O above pos hg)
  · exact Set.indicator_of_notMem (fun h ↦ pos h) _

/-- At infinity every upper index greater than one contributes zero.
The interval (0,1] contributes at most the actual coefficient rank. -/
theorem twistedDual_swan_infinity (large : 3 < p) (W : WeierstrassCurve (RatFunc K))
    (ψ : AddChar k Coeff) (nt : ψ ≠ 1) {z : GenericPoint K}
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) RatFunc.X)
    (O : ValuationSubring (GenericPoint K))
    (above : O.comap (algebraMap (RatFunc K) (GenericPoint K)) = (infinity K).valuationSubring) :
    upperSwan O (coefficientTwist (extendIntegral (curveTateAction W)).dual (ArtinSchreierTwist.character ψ root))
      ≤ finrank Coeff (Dual Coeff (Coeff ⊗[ℤ_[2]] curveTate W)) := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  let n := finrank Coeff (Dual Coeff (Coeff ⊗[ℤ_[2]] curveTate W))
  apply le_trans (b := ∫⁻ t : ℝ, (Set.Ioc (0:ℝ) 1).indicator (fun _ ↦ (n:ℝ≥0∞)) t)
  · apply lintegral_mono
    intro u
    by_cases pos : 0 < u
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr pos)]
      by_cases low : u ≤ 1
      · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨pos,low⟩)]
        exact_mod_cast Nat.sub_le _ _
      · rw [Set.indicator_of_notMem (fun h : u ∈ Set.Ioc (0:ℝ) 1 ↦ low h.2), codim_zero_of_fixed]
        · simp
        · intro g hg
          exact twistedDual_one W _ g (upperAt_fixesTate large W _ infinity_surjective O above pos hg)
            (infinity_char (p := p) ψ nt root O above (lt_of_not_ge low) hg)
    · rw [Set.indicator_of_notMem (fun h : u ∈ Set.Ioi (0:ℝ) ↦ pos h)]
      exact zero_le
  · rw [lintegral_indicator_const measurableSet_Ioc,Real.volume_Ioc]
    simp [n]

end DimensionGrowth.EllipticArtinSchreier


namespace DimensionGrowth.FixedSquareEllipticOpen

open EllipticArtinSchreier KloostermanPolynomialCover

/-- For the pencil and the lift of its original complex character, the only
possible Swan contribution is at infinity, where it is at most two. This
holds for every choice of prolongation on the geometric generic field. -/
theorem additiveTwistedTate_swan {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] (large : 3 < p)
    (m d e : k) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
    {z : GenericPoint (Alg k)}
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k)) RatFunc.X)
    (v : Valuation (RatFunc (Alg k)) ℤᵐ⁰) [v.IsTrivialOn (Alg k)] (nv : Function.Surjective v)
    (O : ValuationSubring (GenericPoint (Alg k)))
    (above : O.comap (algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k))) = v.valuationSubring) :
    let ρ := (extendIntegral (curveTateAction (fixedSquareGenericCurve m d e))).dual
    let χ := ArtinSchreierTwist.character (twoAdicLift ι ψ) root
    upperSwan O (coefficientTwist ρ χ) ≤ if v.IsEquiv (infinity (Alg k)) then 2 else 0 := by
  dsimp only
  by_cases atInfinity : v.IsEquiv (infinity (Alg k))
  · rw [ite_eq_left atInfinity]
    have equal := Valuation.eq_of_isEquiv_of_surjective nv infinity_surjective atInfinity
    subst v
    have h := twistedDual_swan_infinity large (fixedSquareGenericCurve m d e) (twoAdicLift ι ψ)
      (twoAdicLift_ne_one ι nt) root O above
    simpa only [(geometricGeneric_ranks m d e).2.2, Nat.cast_ofNat] using h
  · rw [ite_eq_right atInfinity, twistedDual_swan_finite large _ _ root v nv atInfinity O above]

end DimensionGrowth.FixedSquareEllipticOpen
