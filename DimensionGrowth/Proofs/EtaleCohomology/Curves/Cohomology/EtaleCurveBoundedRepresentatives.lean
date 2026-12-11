/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurvePoleFiltration
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurveSeparatingParameter
public import Mathlib.Algebra.Polynomial.Basis

/-! A weak Riemann inequality on a smooth proper geometric curve. A basis
of its affine normalization over the parameter polynomial ring gives
linear systems whose dimensions grow with the degree of the pole divisor. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Module Polynomial
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections

variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C]
  (f : C ⟶ Spec (.of k)) [IsProper f] (dim : topologicalKrullDim C = 1)
  (regular : ∀ x : closedPoints C, IsDiscreteValuationRing (C.presheaf.stalk x.val))

omit [IsAlgClosed k] [IsProper f] in
include regular in
private theorem pole_growth_of_basis [Algebra k C.functionField]
    (scalars : algebraMap k C.functionField = EtaleField.functionFieldConstants f)
    {A : Type} [CommRing A] [Algebra k[X] A] [Algebra k A] [IsScalarTower k k[X] A]
    (e : A →ₐ[k] C.functionField) (inject : Function.Injective e)
    (t : Additive C.functionFieldˣ) (param : e (algebraMap k[X] A X) = t.toMul.val)
    {ι : Type} [Fintype ι] (basis : Basis ι k[X] A)
    (degree : WeilDivisor.degree (ordinaryClosedPrincipalDivisor C dim t)⁻ = Fintype.card ι) :
    ∃ H : WeilDivisor (closedPoints C), 0 ≤ H ∧
      ∀ N : ℕ, ∃ U : Submodule k C.functionField, FiniteDimensional k U ∧
        (N : ℤ) * WeilDivisor.degree (ordinaryClosedPrincipalDivisor C dim t)⁻ ≤ finrank k U ∧
        ordinarySectionBounds (H + N • (ordinaryClosedPrincipalDivisor C dim t)⁻) U := by
  classical
  let p := ordinaryClosedPrincipalDivisor C dim
  let b (i : ι) : Additive C.functionFieldˣ := Additive.ofMul (Units.mk0 (e (basis i))
    (fun h ↦ basis.ne_zero i (inject (h.trans (map_zero e).symm))))
  let H := ∑ i, (p (b i))⁻
  have hi (i : ι) : (p (b i))⁻ ≤ H := Finset.single_le_sum
    (f := fun j ↦ (p (b j))⁻) (fun _ _ ↦ negPart_nonneg _) (Finset.mem_univ i)
  refine ⟨H,Finset.sum_nonneg fun _ _ ↦ negPart_nonneg _,fun N ↦ ?_⟩
  let inc (q : Fin N × ι) : ℕ × ι := (q.1.val,q.2)
  have inj : Function.Injective inc := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    obtain ⟨first,last⟩ := Prod.mk.inj h
    exact Prod.ext (Fin.ext first) last
  let v (q : Fin N × ι) := e (((basisMonomials k).smulTower basis) (inc q))
  have independent : LinearIndependent k v :=
    (((basisMonomials k).smulTower basis).linearIndependent.comp inc inj).map' e.toLinearMap
      (LinearMap.ker_eq_bot.mpr inject)
  let U := Submodule.span k (Set.range v)
  have size : finrank k U = N * Fintype.card ι := by simpa [U] using finrank_span_eq_card independent
  refine ⟨U,FiniteDimensional.span_of_finite k (Set.finite_range v),by rw [degree,size,Nat.cast_mul],?_⟩
  apply ordinarySectionBounds_span f scalars regular
  rintro _ ⟨q,rfl⟩ _ x
  have vq : v q = t.toMul.val ^ q.1.val * (b q.2).toMul.val := by
    change e (((basisMonomials k).smulTower basis) (inc q)) = _ 
    rw [Basis.smulTower_apply,coe_basisMonomials]
    change e (monomial q.1.val 1 • basis q.2) = _
    rw [monomial_one_right_eq_X_pow,Algebra.smul_def,
      map_mul,map_pow,map_pow,param]
    rfl
  have co (a) := ordinaryClosedPrincipalDivisor_coeff C dim a x
  have cb := WeilDivisor.coeff_le_coeff (hi q.2) x
  rw [WeilDivisor.coeff_negPart,co] at cb
  rw [WeilDivisor.coeff_add,WeilDivisor.coeff_nsmul,WeilDivisor.coeff_negPart,co,vq,
    C.ord_mul (pow_ne_zero _ t.toMul.ne_zero) (b q.2).toMul.ne_zero,C.ord_pow]
  change -(H.coeff x + (N:ℤ) * max (-C.ord t.toMul.val x.val) 0) ≤
    (q.1.val : ℤ) * C.ord t.toMul.val x.val + C.ord (b q.2).toMul.val x.val
  have qle : (q.1.val : ℤ) ≤ N := by exact_mod_cast q.1.isLt.le
  have mult := mul_le_mul_of_nonneg_right qle (le_max_right (-C.ord t.toMul.val x.val) 0)
  have bound := mul_le_mul_of_nonneg_left (le_max_left (-C.ord t.toMul.val x.val) 0)
    (Int.natCast_nonneg q.1.val)
  nlinarith [le_max_left (-C.ord (b q.2).toMul.val x.val) 0]

include f regular in
/-- One integer, depending only on the curve, suffices to translate every
divisor of at least that degree to an effective divisor. -/
theorem geometricCurve_uniform_effective_degree :
    ∃ m : ℕ, ∀ D : WeilDivisor (closedPoints C), (m : ℤ) ≤ WeilDivisor.degree D →
      ∃ a, 0 ≤ D + ordinaryClosedPrincipalDivisor C dim a := by
  classical
  let := (EtaleField.functionFieldConstants f).toAlgebra
  obtain ⟨g,tr,fin,_⟩ := geometricCurve_separatingRationalMap f dim
  let := g.toRingHom.toAlgebra
  let φ := g.toRingHom.comp (algebraMap k[X] (RatFunc k))
  let := φ.toAlgebra
  have : IsScalarTower k[X] (RatFunc k) C.functionField := .of_algebraMap_eq' rfl
  have : FiniteDimensional (RatFunc k) C.functionField := fin
  have base (c : k) : φ (Polynomial.C c) = EtaleField.functionFieldConstants f c := by
    change g (algebraMap k[X] (RatFunc k) (Polynomial.C c)) = _
    rw [RatFunc.algebraMap_C]
    exact g.commutes c
  have : IsScalarTower k k[X] C.functionField := .of_algebraMap_eq fun c ↦ (base c).symm
  let A := integralClosure k[X] C.functionField
  let e := (integralClosure k[X] C.functionField).val.restrictScalars k
  have : Module.Finite k[X] A := finite_polynomial_normalization_of_perfect k C.functionField
  have : IsDedekindDomain A := polynomialNormalization_dedekind k C.functionField
  have : Module.Flat k[X] A := polynomialNormalization_flat k C.functionField
  have : IsFractionRing A C.functionField :=
    IsIntegralClosure.isFractionRing_of_finite_extension k[X] (RatFunc k) C.functionField A
  let t := Additive.ofMul (Units.mk0 (g RatFunc.X) tr.ne_zero)
  have param : e (algebraMap k[X] A X) = t.toMul.val := by
    change g (algebraMap k[X] (RatFunc k) X) = g RatFunc.X
    rw [RatFunc.algebraMap_X]
  have degree := ordinaryNormalizedFibre_degree f dim regular A base 0 t (by
    change g RatFunc.X = φ (X - Polynomial.C 0)
    rw [map_zero,sub_zero]
    exact param.symm)
  let p := ordinaryClosedPrincipalDivisor C dim
  have de : WeilDivisor.degree (p t)⁻ = WeilDivisor.degree (p t)⁺ := by
    have h := properCurve_principalDivisor_degree f dim regular t
    rw [← posPart_sub_negPart (p t),map_sub] at h
    omega
  have nc : t.toMul.val ∉ Set.range (EtaleField.functionFieldConstants f) := by
    rintro ⟨c,eq⟩
    change algebraMap k C.functionField c = g RatFunc.X at eq
    exact tr (eq ▸ isAlgebraic_algebraMap (A := C.functionField) c)
  obtain ⟨H,hH,growth⟩ := pole_growth_of_basis f dim regular rfl e Subtype.val_injective t param
    (Module.finBasis k[X] A) (by simpa using de.trans degree)
  refine ⟨(WeilDivisor.degree H).toNat+1,fun D high ↦ ?_⟩
  exact ordinaryDivisor_effective_of_pole_filtration f dim regular rfl t nc H hH growth D (by omega)

include regular in
/-- The two-torsion condition has a uniformly bounded effective representative
`A`. The functions in its complete linear system are all constants, and its
double minus the corresponding multiple of the base point is principal. -/
theorem geometricCurve_uniform_twoTorsion_representative :
    ∃ m : ℕ, ∀ (o : closedPoints C) (D : WeilDivisor (closedPoints C))
      (a : Additive C.functionFieldˣ), 2 • D = ordinaryClosedPrincipalDivisor C dim a →
      ∃ n ≤ m, ∃ (A : WeilDivisor (closedPoints C)) (b c : Additive C.functionFieldˣ),
        0 ≤ A ∧ WeilDivisor.degree A = n ∧ A.coeff o = 0 ∧
        A = D + n • WeilDivisor.ofPoint o + ordinaryClosedPrincipalDivisor C dim b ∧
        2 • (A - n • WeilDivisor.ofPoint o) = ordinaryClosedPrincipalDivisor C dim c ∧
        ∀ z, 0 ≤ A + ordinaryClosedPrincipalDivisor C dim z →
          z.toMul.val ∈ Set.range (EtaleField.functionFieldConstants f) := by
  obtain ⟨m,hm⟩ := geometricCurve_uniform_effective_degree f dim regular
  refine ⟨m,fun o D a ha ↦ ?_⟩
  have h := congrArg WeilDivisor.degree ha
  rw [map_nsmul,properCurve_principalDivisor_degree f dim regular,nsmul_eq_mul] at h
  have hd : WeilDivisor.degree D = 0 := by omega
  have bound := hm (D + m • WeilDivisor.ofPoint o) (by simp [hd])
  obtain ⟨n,le,A,b,eq,eff,deg,away,_,rigid⟩ :=
    ordinaryDegreeZero_minimal_effectiveRepresentative f dim regular D hd o m bound
  refine ⟨n,le,A,b,a+2 • b,eff,deg,away,eq,?_,rigid⟩
  rw [map_add,map_nsmul,← ha,eq]
  abel

end DimensionGrowth.EtaleCompactSections
