/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Divisors.EtaleCurveContactDivisorBounds
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveDoubleContact
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveReducedFibreOrders
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveNormalizedContact

/-! Two-divisibility of degree-zero divisor classes on a smooth proper
geometric curve, by bounded moving contact on a separating finite chart. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory IsDedekindDomain Polynomial DimensionGrowth.CurveInterpolation
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C]

private theorem affineOrderLower {R : Type} [CommRing R] [IsDedekindDomain R]
    [Algebra R C.functionField] [IsFractionRing R C.functionField]
    (f : C ⟶ Spec (.of k)) [IsProper f] [C.IsSeparated] (r : k →+* R)
    (scalars : (algebraMap R C.functionField).comp r = EtaleField.functionFieldConstants f)
    (dim : topologicalKrullDim C = 1) (regular : ∀ x : closedPoints C, IsDiscreteValuationRing (C.presheaf.stalk x.val))
    (p : HeightOneSpectrum R) (g : R) (hg : g ≠ 0) (w : ℕ)
    (bound : (w : ℕ∞) ≤ Ring.ord (Localization.AtPrime p.asIdeal) (algebraMap R _ g)) :
    (w : ℤ) ≤ C.ord (algebraMap R C.functionField g) (affinePrimeCenter f r scalars dim regular p).val := by
  rw [affinePrimeCenter_regularOrder f r scalars dim regular p g hg]
  have nz : algebraMap R (Localization.AtPrime p.asIdeal) g ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R _)).mpr hg
  have : IsDiscreteValuationRing (Localization.AtPrime p.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R p.ne_bot _
  have finite := Ring.ord_ne_top (show algebraMap R (Localization.AtPrime p.asIdeal) g ∈ nonZeroDivisors _ by simpa using nz)
  exact_mod_cast (by simpa using ENat.toNat_le_toNat bound finite : w ≤ _)

/-- Every degree-zero Weil divisor class on a smooth proper integral curve
over an algebraically closed field of characteristic different from two
has a half for the ordinary principal-divisor map. -/
theorem geometricCurve_ordinaryDegreeZeroDivision (f : C ⟶ Spec (.of k)) [IsProper f]
    [SmoothOfRelativeDimension 1 f] (dim : topologicalKrullDim C = 1)
    (D : WeilDivisor (closedPoints C)) (degree : WeilDivisor.degree D = 0) :
    ∃ (E : WeilDivisor (closedPoints C)) (a : Additive C.functionFieldˣ),
      D = 2 • E + ordinaryClosedPrincipalDivisor C dim a := by
  classical
  let regular (x : closedPoints C) := smoothCartier_closedPointDVR f x.val x.property
  letI := (EtaleField.functionFieldConstants f).toAlgebra
  have : C.IsSeparated := ⟨by rw [← Limits.terminal.comp_from f]; infer_instance⟩
  obtain ⟨φ,tr,finite,data⟩ := geometricCurve_normalizedCompleteContact_finite f dim regular
  letI := φ.toRingHom.toAlgebra
  let ψ := φ.toRingHom.comp (algebraMap k[X] (RatFunc k))
  letI := ψ.toAlgebra
  have : IsScalarTower k[X] (RatFunc k) C.functionField := .of_algebraMap_eq' rfl
  have : IsScalarTower k k[X] C.functionField := .of_algebraMap_eq fun a ↦ by
    change algebraMap k C.functionField a = φ (algebraMap k[X] (RatFunc k) (Polynomial.C a))
    rw [RatFunc.algebraMap_C]
    exact (φ.commutes a).symm
  let R := integralClosure k[X] C.functionField
  let e := (integralClosure k[X] C.functionField).val.restrictScalars k
  let t := φ RatFunc.X
  letI : FiniteDimensional (RatFunc k) C.functionField := finite
  obtain ⟨finiteNorm,v,compare,contact⟩ := data
  letI : Module.Finite k[X] R := finiteNorm
  have : IsDedekindDomain R := polynomialNormalization_dedekind k C.functionField
  have : Module.Flat k[X] R := polynomialNormalization_flat k C.functionField
  have : IsFractionRing R C.functionField :=
    IsIntegralClosure.isFractionRing_of_finite_extension k[X] (RatFunc k) C.functionField R
  have scal : (algebraMap R C.functionField).comp (algebraMap k R) = EtaleField.functionFieldConstants f :=
    (IsScalarTower.algebraMap_eq k R C.functionField).symm
  let center := affinePrimeCenter f (algebraMap k R) scal dim regular
  have inject : Function.Injective center := affinePrimeCenter_injective f (algebraMap k R) scal dim regular
  have hit (z : closedPoints C) : z ∈ Set.range center ↔ 0 ≤ C.ord t z.val := by
    apply affinePrimeCenter_range_parameter f (algebraMap k R) scal dim regular t
    · change φ (algebraMap k[X] (RatFunc k) X) = t
      rw [RatFunc.algebraMap_X]
    · intro b
      change φ (algebraMap k[X] (RatFunc k) (Polynomial.C b)) = _
      rw [RatFunc.algebraMap_C]
      exact φ.commutes b
  obtain ⟨h,nh,_,s,c,_,_,reduced,o,family⟩ := contact 1
  let A := localizedParameterChart R h
  let I := fullFibreMarks R s
  let J := {p : (rationalParameterIdeal c).primesOver R // p ≠ o}
  let r := IsScalarTower.toAlgHom k R A
  let basePt {u : k} (q : (rationalParameterIdeal u).primesOver R) := center (affineEvaluationPrime (parameterFibrePoint q))
  let den := algebraMap k[X] R ((X - Polynomial.C c) * (s.prod fun u ↦ X - Polynomial.C u) ^ 2)
  have denNZ : den ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective k[X] R)).mpr
    (mul_ne_zero (X_sub_C_ne_zero _) (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun u _ ↦ X_sub_C_ne_zero _)))
  have ni : e den ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R C.functionField)).mpr denNZ
  obtain ⟨x₀,V,_,mem,mark⟩ := completeFibreContact_affineOrders h s o e v family
  obtain ⟨bad,hbad⟩ := cofinite_contactChart_evaluations h V x₀ mem
  letI : Finite (contactPolePlaces C t) := finite_contactPolePlaces dim t tr.ne_zero
  let poles := (Set.finite_range (fun z : contactPolePlaces C t ↦ z.val)).toFinset
  apply ordinaryDegreeZero_divide_of_cofiniteContact f dim (poles ∪ bad.image center) (basePt o)
    (fun j : I ↦ basePt j.2) _ D degree
  intro x hx
  have nonpole : 0 ≤ C.ord t x.val := by
    by_contra! pole
    apply hx ∘ Finset.mem_union_left _
    exact (Set.finite_range (fun z : contactPolePlaces C t ↦ z.val)).mem_toFinset.mpr ⟨⟨x,pole⟩,rfl⟩
  obtain ⟨P,rfl⟩ := (hit x).mpr nonpole
  obtain ⟨x',mem',atP⟩ := hbad P (fun hp ↦ hx (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))
  obtain ⟨y,g,ng,bounded,distinct,orders⟩ := mark x' mem'
  let z : Option I ⊕ J → R →ₐ[k] k := Sum.elim (fun i ↦ (Option.elim' x' y i).comp r) (fun j ↦ parameterFibrePoint j.val)
  let M (i : Option I ⊕ J) := center (affineEvaluationPrime (z i))
  let Y (i : I) := M (.inl (some i))
  have m0 : M (.inl none) = center P := congrArg center atP
  have mEq : Sum.elim (Option.elim' (center P) Y) (fun j : J ↦ basePt j.val) = M := by
    funext i
    rcases i with (i|j)
    · cases i with
      | none => exact m0.symm
      | some i => rfl
    · rfl
  have gn : e g ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R C.functionField)).mpr ng
  refine ⟨Y,Additive.ofMul (Units.mk0 (e g / e den) (div_ne_zero gn ni)),?_⟩
  apply ordinaryContact_divisor_lowerBound dim (basePt o) (center P) (fun i : I ↦ basePt i.2) Y
    (fun j : J ↦ basePt j.val) (Set.range center) (e g) (e den) gn ni
  · rintro _ ⟨Q,rfl⟩
    have eq := centerOrder_contactDenominator f scal dim regular s c reduced Q
    change C.ord (e den) (center Q).val = _ at eq
    rw [eq]
    simp only [basePt,inject.eq_iff]
    let val (q : (rationalParameterIdeal c).primesOver R) : ℤ := if affineEvaluationPrime (parameterFibrePoint q) = Q then 1 else 0
    let B : ℤ := ∑ i : I, if affineEvaluationPrime (parameterFibrePoint i.2) = Q then 1 else 0
    have identity : (∑ j, val j) + 2 * B = (val o + 2 * B) + ∑ j : {j // j ≠ o}, val j.val := by
      rw [Fintype.sum_eq_add_sum_subtype_ne val o]
      abel
    convert identity using 1 <;> congr!
  · rintro _ ⟨Q,rfl⟩
    exact affineOrderLower f (algebraMap k R) scal dim regular Q g ng 0 (by exact bot_le)
  · intro point off
    have neg : C.ord t point.val < 0 := lt_of_not_ge (fun nonneg ↦ off ((hit point).mpr nonneg))
    exact (compare ⟨point,neg⟩ _ (div_ne_zero gn ni)).mp (bounded ⟨point,neg⟩)
  · intro i
    cases i with
    | none => exact ⟨P,rfl⟩
    | some i => exact ⟨_,rfl⟩
  · rw [mEq]
    exact inject.comp distinct
  · rw [← m0]
    exact affineOrderLower f (algebraMap k R) scal dim regular _ g ng 1 (orders (.inl none))
  · intro i
    exact affineOrderLower f (algebraMap k R) scal dim regular _ g ng 2 (orders (.inl (some i)))
  · intro j
    exact affineOrderLower f (algebraMap k R) scal dim regular _ g ng 1 (orders (.inr j))

end DimensionGrowth.EtaleCompactSections
