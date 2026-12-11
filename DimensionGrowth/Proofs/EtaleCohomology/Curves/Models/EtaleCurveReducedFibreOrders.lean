/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Divisors.CurveCompleteFibreOrders
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveAffineCenters

/-! In the normalized affine chart the entire reduced divisor of a translated
parameter is the sum over the closed centers of its fibre, with coefficient
one on each branch. Products of these factors may be read pointwise. -/

@[expose] public noncomputable section
open AlgebraicGeometry IsDedekindDomain Polynomial DimensionGrowth.CurveInterpolation
open scoped Classical
namespace DimensionGrowth.EtaleCompactSections

variable {k R : Type} [Field k] [IsAlgClosed k] [CommRing R] [IsDedekindDomain R]
  [Algebra k R] [Algebra k[X] R] [IsScalarTower k k[X] R] [Module.Finite k[X] R] [Module.IsTorsionFree k[X] R]
  {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C] [Algebra R C.functionField] [IsFractionRing R C.functionField]
  (f : C ⟶ Spec (.of k)) [IsProper f] [C.IsSeparated]
  (scalars : (algebraMap R C.functionField).comp (algebraMap k R) = EtaleField.functionFieldConstants f)
  (dim : topologicalKrullDim C = 1) (regular : ∀ x : closedPoints C, IsDiscreteValuationRing (C.presheaf.stalk x.val))

local notation "center" => affinePrimeCenter f (algebraMap k R) scalars dim regular

/-- Ordinary order of X-u at every finite center. The result sums all
primes over u and hence also covers unmarked branches of the simple fibre. -/
theorem centerOrder_reducedParameter (u : k) [Fintype ((rationalParameterIdeal u).primesOver R)]
    (reduced : ∀ q : (rationalParameterIdeal u).primesOver R,
      (Ring.ord (Localization.AtPrime q.val) (algebraMap k[X] _ (X - Polynomial.C u))).toNat = 1)
    (p : HeightOneSpectrum R) :
    C.ord (algebraMap R C.functionField (algebraMap k[X] R (X - Polynomial.C u))) ((center) p).val =
      ∑ q : (rationalParameterIdeal u).primesOver R,
        (if affineEvaluationPrime (parameterFibrePoint q) = p then (1 : ℤ) else 0) := by
  classical
  let a := algebraMap k[X] R (X - Polynomial.C u)
  have na : a ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective k[X] R)).mpr (X_sub_C_ne_zero _)
  have ker (q : (rationalParameterIdeal u).primesOver R) :
      (affineEvaluationPrime (parameterFibrePoint q)).asIdeal = q.val := parameterFibrePoint_ker q
  have eq := affinePrimeCenter_regularOrder f (algebraMap k R) scalars dim regular p a na
  rw [eq]
  by_cases h : a ∈ p.asIdeal
  · let q : (rationalParameterIdeal u).primesOver R :=
      (primesOverEquivNormalizationPrime R (X - Polynomial.C u) (rationalParameterIdeal_isMaximal u)).symm
        ⟨⟨p.asIdeal,p.isPrime⟩,h⟩
    have same : affineEvaluationPrime (parameterFibrePoint q) = p := HeightOneSpectrum.ext (ker q)
    rw [Finset.sum_eq_single q,if_pos same]
    · have red := reduced q
      change (Ring.ord (Localization.AtPrime p.asIdeal) (algebraMap k[X] _ (X - Polynomial.C u))).toNat = 1 at red
      change ((Ring.ord (Localization.AtPrime p.asIdeal)
        (algebraMap R _ (algebraMap k[X] R (X - Polynomial.C u)))).toNat : ℤ) = 1
      rw [← IsScalarTower.algebraMap_apply,red]
      rfl
    · intro j _ ne
      apply if_neg
      intro eq
      exact ne (Subtype.ext ((ker j).symm.trans (congrArg HeightOneSpectrum.asIdeal eq)))
    · simp
  · have unit : IsUnit (algebraMap R (Localization.AtPrime p.asIdeal) a) :=
      IsLocalization.map_units (Localization.AtPrime p.asIdeal) (⟨a,h⟩ : p.asIdeal.primeCompl)
    rw [Ring.ord_of_isUnit unit]
    have miss (q : (rationalParameterIdeal u).primesOver R) : affineEvaluationPrime (parameterFibrePoint q) ≠ p := by
      intro eq
      apply h
      rw [← (congrArg HeightOneSpectrum.asIdeal eq),ker]
      exact (Ideal.mem_of_liesOver q.val (rationalParameterIdeal u) _).mp (Ideal.subset_span rfl)
    simp [miss]

/-- At each finite center the denominator has one copy of every branch
of the simple fibre and two copies of every branch of every squared fibre. -/
theorem centerOrder_contactDenominator (s : Finset k) (c : k)
    [∀ u : k, Fintype ((rationalParameterIdeal u).primesOver R)]
    (reduced : ∀ u, u = c ∨ u ∈ s → ∀ q : (rationalParameterIdeal u).primesOver R,
      (Ring.ord (Localization.AtPrime q.val) (algebraMap k[X] _ (X - Polynomial.C u))).toNat = 1)
    (p : HeightOneSpectrum R) :
    let ev := (algebraMap R C.functionField).comp (algebraMap k[X] R)
    let den := (X - Polynomial.C c) * (s.prod fun u ↦ X - Polynomial.C u) ^ 2
    let point {u : k} (q : (rationalParameterIdeal u).primesOver R) := affineEvaluationPrime (parameterFibrePoint q)
    C.ord (ev den) ((center) p).val =
      (∑ q : (rationalParameterIdeal c).primesOver R, if point q = p then (1 : ℤ) else 0) +
      2 * ∑ q : fullFibreMarks R s, if point q.2 = p then (1 : ℤ) else 0 := by
  classical
  let ev := (algebraMap R C.functionField).comp (algebraMap k[X] R)
  have inj := (IsFractionRing.injective R C.functionField).comp (FaithfulSMul.algebraMap_injective k[X] R)
  have nz (u : k) : ev (X - Polynomial.C u) ≠ 0 := (map_ne_zero_iff ev inj).mpr (X_sub_C_ne_zero _)
  dsimp only
  rw [map_mul,map_pow,map_prod,Scheme.ord_mul (nz c) (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (fun u _ ↦ nz u))),
    Scheme.ord_pow,Scheme.ord_prod _ _ _ (fun u _ ↦ nz u)]
  have eq (u : k) (hu : u = c ∨ u ∈ s) := centerOrder_reducedParameter f scalars dim regular u (reduced u hu) p
  simp only [ev,RingHom.comp_apply]
  rw [eq c (Or.inl rfl),Fintype.sum_sigma]
  congr 2
  rw [← Finset.sum_coe_sort s]
  apply Finset.sum_congr rfl
  intro i _
  exact eq i.val (Or.inr i.property)

end DimensionGrowth.EtaleCompactSections
