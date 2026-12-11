/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeParameterDeckModel
import Mathlib.AlgebraicGeometry.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-! Function-field coordinates of the normalized prime Artin–Schreier cover.
The rational parameter uses the chart [T:1] of the original projective line.
The generator is the actual root of the original affine covering algebra. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped IntermediateField nonZeroDivisors
namespace DimensionGrowth.Fourier
open ArtinSchreierTwist EtaleCompactSections EllipticArtinSchreier EtaleCompactSections.ParameterProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra primeParameterChartDomain primeParameterIntegralLine
  primeParameterIntegralModel primeParameterDominantProjection primeParameterEtaleAffine primeParameterFiniteAffine
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

local instance primeParameterAffineRingAlgebra (R : Type) [CommRing R] [IsDomain R] :
    Algebra R (Spec (.of R)).functionField := instAlgebraCarrierFunctionFieldSpec (.of R)
local instance primeParameterAffineRingFraction (R : Type) [CommRing R] [IsDomain R] :
    IsFractionRing R (Spec (.of R)).functionField := functionField_isFractionRing_of_affine (.of R)

section Chart
variable {R : Type} [CommRing R] [IsDomain R] {X : Scheme.{0}} [IsIntegral X]
    (j : Spec (.of R) ⟶ X) [IsOpenImmersion j]
local notation "E₀" => (Spec (.of R)).functionField

/-- Send an affine-chart function to its unique rational extension on the integral scheme. -/
def parameterChartRational : R →+* X.functionField :=
  (inv j.functionFieldMap).hom.comp (algebraMap R (E₀))

theorem parameterChartRational_restrict (t : R) :
    j.functionFieldMap.hom (parameterChartRational j t) = algebraMap R (E₀) t :=
  ConcreteCategory.congr_hom (IsIso.inv_hom_id j.functionFieldMap) _

private theorem hasChartQuotient (x : X.functionField) :
    ∃ u v : R, x = parameterChartRational j u / parameterChartRational j v := by
  obtain ⟨u,v,_,eq⟩ := IsFractionRing.div_surjective R (j.functionFieldMap.hom x)
  refine ⟨u,v,j.functionFieldMap.hom.injective ?_⟩
  rw [map_div₀,parameterChartRational_restrict,parameterChartRational_restrict]
  exact eq.symm

private theorem affinePullbackConstants {S : Type} [CommRing S] [IsDomain S]
    (h : R →+* S) [IsDominant (Spec.map (CommRingCat.ofHom h))] (a : R) :
    (Spec.map (CommRingCat.ofHom h)).functionFieldMap.hom (algebraMap R (E₀) a) =
      algebraMap S (Spec (.of S)).functionField (h a) := by
  let f := Spec.map (CommRingCat.ofHom h)
  have w := f.SpecMap_functionFieldMap_fromSpecStalk
  rw [Spec.fromSpecStalk_eq',Spec.fromSpecStalk_eq',← Spec.map_comp,← Spec.map_comp] at w
  exact ConcreteCategory.congr_hom (Spec.map_injective w) a

private theorem chartRational_square {S : Type} [CommRing S] [IsDomain S] {Y : Scheme.{0}} [IsIntegral Y]
    (i : Spec (.of S) ⟶ Y) [IsOpenImmersion i] (g : Y ⟶ X) [IsDominant g]
    (h : R →+* S) [IsDominant (Spec.map (CommRingCat.ofHom h))]
    (square : i ≫ g = Spec.map (CommRingCat.ofHom h) ≫ j) (a : R) :
    g.functionFieldMap.hom (parameterChartRational j a) = parameterChartRational i (h a) := by
  have congr_map {v w : Spec (.of S) ⟶ X} [IsDominant v] [IsDominant w] (eq : v = w) :
      v.functionFieldMap = w.functionFieldMap := by subst w; rfl
  have maps := (Scheme.Hom.functionFieldMap_comp i g).symm.trans
    ((congr_map square).trans (Scheme.Hom.functionFieldMap_comp (Spec.map (CommRingCat.ofHom h)) j))
  apply i.functionFieldMap.hom.injective
  exact (ConcreteCategory.congr_hom maps (parameterChartRational j a)).trans (by
    change (Spec.map (CommRingCat.ofHom h)).functionFieldMap.hom
       (j.functionFieldMap.hom (parameterChartRational j a)) = i.functionFieldMap.hom (parameterChartRational i (h a))
    rw [parameterChartRational_restrict,parameterChartRational_restrict]
    exact affinePullbackConstants h a)

end Chart
variable (K : Type) [Field K]
local notation "B" => binaryProjectiveLine K
local notation "T" => parameterLineChart K
local notation "F₀" => (Spec (.of K[X])).functionField

/-- The standard coordinate `[T:1]` identifies the projective-line function field with `K(T)`. -/
def primeParameterFunctionFieldEquiv : (B).functionField ≃+* RatFunc K :=
  ((asIso (T).functionFieldMap).commRingCatIsoToRingEquiv).trans
    (IsLocalization.algEquiv (nonZeroDivisors K[X]) (F₀) (RatFunc K)).toRingEquiv

theorem primeParameterFunctionFieldEquiv_polynomial (t : K[X]) :
    primeParameterFunctionFieldEquiv K (parameterChartRational (T) t) = algebraMap K[X] (RatFunc K) t := by
  let s := IsLocalization.algEquiv (nonZeroDivisors K[X]) (F₀) (RatFunc K)
  change s ((T).functionFieldMap.hom (parameterChartRational (T) t)) = _
  rw [parameterChartRational_restrict]
  exact s.commutes t

/-- The coefficient characteristic on the projective line's function field. -/
theorem primeParameterFunctionField_charP {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] :
    CharP (B).functionField p := by
  have : CharP K p := (Algebra.charP_iff (ZMod p) K p).mp inferInstance
  have : CharP (RatFunc K) p := (Algebra.charP_iff K (RatFunc K) p).mp inferInstance
  exact (primeParameterFunctionFieldEquiv K).toRingHom.charP (primeParameterFunctionFieldEquiv K).injective p

variable {K} {P : K[X]} [NeZero P]
local notation "A" => Localization.Away P
local notation "j₀" => (parameterCompactification K P).j
local instance primeParameterAffineChartTarget : IsIntegral (parameterCompactification K P).Xbar := lineIntegral K

/-- The rational phase restricted to the actual chart `Spec K[T,1/P]` is exactly `r`. -/
def primeParameterPhase (r : A) : (B).functionField := parameterChartRational (j₀) r

theorem primeParameterFunctionFieldEquiv_phase (r : A) :
    primeParameterFunctionFieldEquiv K (primeParameterPhase r) = parameterChartToRatFunc r := by
  have eq : (primeParameterFunctionFieldEquiv K).toRingHom.comp (parameterChartRational (j₀)) =
      parameterChartToRatFunc (P := P) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers P)
    apply RingHom.ext
    intro t
    change primeParameterFunctionFieldEquiv K (parameterChartRational (j₀) (algebraMap K[X] (A) t)) =
      parameterChartToRatFunc (algebraMap K[X] (A) t)
    have : IsDominant (parameterInclusion P) := (parameterInclusion P).isDominant_of_isOpenMap (parameterInclusion P).isOpenMap
    have : IsDominant (𝟙 (B)) := ⟨denseRange_id⟩
    have fac := chartRational_square (T) (j₀) (𝟙 (B)) (algebraMap K[X] (A))
      (Category.comp_id ((j₀) : parameterOpen P ⟶ B)) t
    have idMap := ConcreteCategory.congr_hom (Scheme.Hom.functionFieldMap_id (X := B)) (parameterChartRational (T) t)
    exact (congrArg (primeParameterFunctionFieldEquiv K) (fac.symm.trans idMap)).trans
      ((primeParameterFunctionFieldEquiv_polynomial K t).trans (parameterChartToRatFunc_onPolynomial (P := P) t).symm)
  exact DFunLike.congr_fun eq r

/-- A geometrically nontrivial Artin–Schreier class in the parameter function field
has an integral cover over the whole principal chart. -/
theorem primeParameterCoverIntegral_of_noRoot {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (r : Localization.Away P) (free : ∀ w : RatFunc K, w^p-w ≠ parameterChartToRatFunc r) :
    IsIntegral (Spec (.of (Cover (ZMod p) r))) := by
  have : CharP K p := (Algebra.charP_iff (ZMod p) K p).mp inferInstance
  have : CharP (RatFunc K) p := (Algebra.charP_iff K (RatFunc K) p).mp inferInstance
  let φ := parameterChartToRatFunc (P := P)
  let f := equation (ZMod p) r
  have irr : Irreducible ((Polynomial.X^p - Polynomial.X - Polynomial.C (φ r)) : (RatFunc K)[X]) :=
    TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C p free
  have prime : Prime (f.map φ) := by
    change Prime ((Polynomial.X ^ Fintype.card (ZMod p) - (Polynomial.X + Polynomial.C r)).map φ)
    simpa only [Polynomial.map_sub,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.map_C,ZMod.card,sub_sub] using irr.prime
  have mon : f.Monic := by
    apply (monic_X_pow _).sub_of_left
    rw [degree_X_add_C,degree_X_pow,ZMod.card]
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have : IsDomain (Cover (ZMod p) r) := by
    apply AdjoinRoot.isDomain_of_prime
    refine ⟨mon.ne_zero,fun u ↦ prime.not_isUnit (u.map (Polynomial.mapRingHom φ)),?_⟩
    intro a b hab
    have h := (Polynomial.map_dvd_map φ parameterChartToRatFunc_injective mon).mpr hab
    rw [Polynomial.map_mul] at h
    exact (prime.dvd_or_dvd h).imp (Polynomial.map_dvd_map φ parameterChartToRatFunc_injective mon).mp
      (Polynomial.map_dvd_map φ parameterChartToRatFunc_injective mon).mp
  infer_instance

open scoped WithZero in
/-- A positive prime-to-`p` pole after any rational Artin–Schreier shift makes the original
affine cover integral, even when its unreduced pole order is divisible by `p`. -/
theorem primeParameterCoverIntegral_of_shiftedPole {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (r : Localization.Away P) (ν : Valuation (RatFunc K) ℤᵐ⁰) (t : RatFunc K) {m : ℕ}
    (pos : 0 < m) (nd : ¬ p ∣ m) (pole : ν.ord (parameterChartToRatFunc r - (t^p-t)) = -(m:ℤ)) :
    IsIntegral (Spec (.of (Cover (ZMod p) r))) := by
  have : CharP K p := (Algebra.charP_iff (ZMod p) K p).mp inferInstance
  have : CharP (RatFunc K) p := (Algebra.charP_iff K (RatFunc K) p).mp inferInstance
  apply primeParameterCoverIntegral_of_noRoot
  intro w eq
  apply (ν.ne_pow_sub_self_of_ord_neg_of_not_dvd (Fact.out : p.Prime).one_lt
    (by rw [pole]; omega) (by simpa only [pole,dvd_neg,Int.natCast_dvd_natCast] using nd) (w-t))
  rw [sub_pow_char]
  linear_combination -eq

variable [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] (r : Localization.Away P)
    [int : IsIntegral (Spec (.of (Cover (ZMod p) r)))]
local notation "Z" => Cover (ZMod p) r
local notation "C₀" => primeParameterDeckModel (p := p) r
local notation "g" => (C₀).fb
local notation "j₁" => (C₀).j
local notation "E" => (C₀).Vb.functionField
local instance primeParameterAffineCoverDomain : IsDomain (Z) := (affine_isIntegral_iff (.of (Z))).mp int
local instance primeParameterAffineCoverDominant : IsDominant (Spec.algebraMap (A) (Z)) := by
  exact (Spec.algebraMap (A) (Z)).isDominant_of_isOpenMap (Spec.algebraMap (A) (Z)).isOpenMap

/-- The function on the normalized proper curve induced by the root in its original affine algebra. -/
def primeParameterRoot : E := parameterChartRational (j₁) (generator (ZMod p) r)

theorem primeParameterRoot_restrict :
    (j₁).functionFieldMap.hom (primeParameterRoot (p := p) r) =
      algebraMap (Z) (Spec (.of (Z))).functionField (generator (ZMod p) r) :=
  parameterChartRational_restrict (j₁) _

theorem primeParameterProjection_chart (a : A) :
    (g).functionFieldMap.hom (primeParameterPhase a) = parameterChartRational (j₁) (algebraMap (A) (Z) a) :=
  chartRational_square (j₀) (j₁) (g) (algebraMap (A) (Z)) (C₀).w a

/-- The extension on the complete normalized curves is defined by the original affine
Artin–Schreier equation. Its actual root generates the complete function field. -/
theorem primeParameterRoot_equation_adjoin :
    letI := (g).functionFieldMap.hom.toAlgebra
    (primeParameterRoot (p := p) r)^p - primeParameterRoot (p := p) r =
      algebraMap (B).functionField (E) (primeParameterPhase r) ∧
    IntermediateField.adjoin (B).functionField {primeParameterRoot (p := p) r} = ⊤ := by
  let alg : Algebra (B).functionField (E) := (g).functionFieldMap.hom.toAlgebra
  let t := parameterChartRational (j₁)
  let F := IntermediateField.adjoin (B).functionField {primeParameterRoot (p := p) r}
  have coeff (a : A) : t (algebraMap (A) (Z) a) = algebraMap (B).functionField (E) (primeParameterPhase a) :=
    (primeParameterProjection_chart (p := p) r a).symm
  constructor
  · have eq := congrArg t (generator_equation (ZMod p) r)
    rw [map_sub,map_pow,ZMod.card] at eq
    exact eq.trans (coeff r)
  · apply top_unique
    intro x _
    obtain ⟨u,v,eq⟩ := hasChartQuotient (j₁) x
    have mem (b : Z) : t b ∈ F := by
      have hb : b ∈ Algebra.adjoin (A) {generator (ZMod p) r} := by
        rw [AdjoinRoot.adjoinRoot_eq_top]; trivial
      induction hb using Algebra.adjoin_induction with
      | mem z h => obtain rfl := Set.mem_singleton_iff.mp h; exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
      | algebraMap z => rw [coeff]; exact F.algebraMap_mem _
      | add z w _ _ hz hw => rw [map_add]; exact F.add_mem hz hw
      | mul z w _ _ hz hw => rw [map_mul]; exact F.mul_mem hz hw
    exact eq ▸ F.div_mem (mem u) (mem v)

end DimensionGrowth.Fourier
