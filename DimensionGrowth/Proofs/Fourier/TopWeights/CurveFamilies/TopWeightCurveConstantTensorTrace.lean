/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveFibreTwist
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightConstantTensorCoinvariants
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveDualTraceConjugation

/-! The degree-one compact trace of a tensor with a geometrically constant
arithmetic coefficient, obtained by canceling the degree-two traces. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable (B : BigEtaleSite.{0}) (U : B.Scheme) [IsNoetherian U.obj] [ConnectedSpace U.obj]
  {k : Type} [Field k] [Fintype k] (f : U.obj ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (p n : ℕ) [Fact p.Prime] [CharP k p]
  (hcard : Fintype.card k = p^n) (hp : 2 ≠ p) (x : GeometricPoint U.obj)
  (E : Type) [Field E] [Algebra ℚ_[2] E] [FiniteDimensional ℚ_[2] E] {d : ℕ}
  (b : Module.Basis (Fin d) ℚ_[2] E) {r : ℕ}
  (σ : EtaleFundamentalGroup U.obj x →* GL (Fin r) E) (ct : Continuous (restrictScalarsRep b σ))
  (ι : ℚ_[2] →+* ℂ) (θ : E →+* ℂ) (agree : ∀ c, θ (algebraMap ℚ_[2] E c) = ι c)
local notation "Fr" y:arg => geometricFrobeniusFamily f x y
local notation "Cσ" τ:arg c:arg => restrictScalarsRepCoefficientSheaf B U x b τ c


/-- Trace of the N-th Frobenius power on the actual E-linear compact group. -/
@[expose] def coefficientCompactTracePower (a : ℤ) (N : ℕ) : E :=
  let C := Cσ σ ct
  letI := C.rationalCohomologyModule f j (Alg k) a E
  LinearMap.trace E _ ((C.rationalGeometricCompactlySupportedFrobenius f j (Alg k) a E p n hcard)^N)

variable [SmoothOfRelativeDimension 1 f]
  [ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k (Alg k)))))]
local notation "H" => (etaleFundamentalGroupMap f x).toMonoidHom.ker
local notation "Tr" ρ:arg h:arg a:arg N:arg => coefficientCompactTracePower B U f j p n hcard x E b ρ h a N

include hp in
private theorem topTrace (φ : EtaleFundamentalGroup U.obj x)
    (hφ : etaleFundamentalGroupMap f x φ = (finiteFieldFrobenius p n hcard (x.map f))⁻¹) (N : ℕ) :
    (Tr σ ct 2 N) = (((p^n:ℕ):E)^N) * LinearMap.trace E _ ((coinvariantsFrobenius (H) σ φ)^N) := by
  let C := Cσ σ ct
  let := C.rationalCohomologyModule f j (Alg k) 2 E
  let F := C.rationalGeometricCompactlySupportedFrobenius f j (Alg k) 2 E p n hcard
  let a := coinvariantsFrobenius (H) σ φ
  obtain ⟨e,act⟩ := curveLinearCoinvariantsInput B U 2 k f j (Alg k) p n hcard hp x E b σ ct φ hφ
  have same : e.conjRingEquiv F = ((p^n:ℕ):E) • a := LinearMap.ext fun v ↦ by
    obtain ⟨w,rfl⟩ := e.surjective v
    change e (F (e.symm (e w))) = ((p^n:ℕ):E) • a (e w)
    rw [e.symm_apply_apply]
    exact act w
  have comp : e.conj (F^N) = ((p^n:ℕ):E)^N • a^N := by
    change e.conjRingEquiv (F^N) = _
    rw [map_pow,same,smul_pow]
  change LinearMap.trace E _ (F^N) = _
  rw [← LinearMap.trace_conj' (F^N) e,comp,map_smul]
  rfl

variable [IsAffine U.obj]
local notation "localSum" ρ:arg N:arg => ∑ᶠ (y : closedPoints U.obj) (_ : residueDegree f y.val ∣ N),
  (residueDegree f y.val : E) * ((((ρ) (Fr y)).val)^(N / residueDegree f y.val)).trace

include hp in
/-- The closed-point trace for a positive power on an affine curve is its degree-two power trace minus its degree-one power trace. -/
theorem coefficientCurve_closedTrace (N : ℕ) (pos : 0 < N) :
    (localSum σ N) = -(Tr σ ct 1 N) + (Tr σ ct 2 N) := by
  have : Nonempty U.obj := ConnectedSpace.toNonempty
  have : Subsingleton (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B U 2 f j (Alg k)
      (Cσ σ ct).toLAdicSheaf 0) :=
    LAdicSheaf.subsingleton_rationalGeometricCompactlySupportedCohomology_zero_of_smoothOfRelativeDimension
      B U 2 f j (Alg k) _ (LAdicSheaf.representationSheaf_isLisse B U x _ ct)
  have formula := curveLinearTraceFormulaInput B U 2 k f j (Alg k) p n hcard hp x E b σ ct N pos
  change _ = ∑ i ∈ Finset.range 3, (-1:E)^i * (Tr σ ct (i:ℤ) N) at formula
  let := (Cσ σ ct).rationalCohomologyModule f j (Alg k) 0 E
  have zero : (Tr σ ct 0 N) = 0 := by
    unfold coefficientCompactTracePower
    exact trace_pow_eq_zero_of_subsingleton _ _
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    zero,mul_zero,zero_add,add_zero,pow_one,neg_one_mul,neg_one_sq,one_mul] using formula

include hp in
/-- For a factor trivial on geometric monodromy, the trace of each Frobenius
power in degree one is the product of the constant matrix trace and the
degree-one trace for the other factor. -/
theorem constantTensor_compactDegreeOneTrace {s : ℕ}
    (c : EtaleFundamentalGroup U.obj x →* GL (Fin s) E) (hc : Continuous (restrictScalarsRep b c))
    (constantOn : ∀ h ∈ (H), c h = 1) (φ : EtaleFundamentalGroup U.obj x)
    (hφ : etaleFundamentalGroupMap f x φ = (finiteFieldFrobenius p n hcard (x.map f))⁻¹)
    (atFrob : ∀ y, c (Fr y) = (c φ)^residueDegree f y.val) (N : ℕ) (pos : 0 < N) :
    let τ := kroneckerRepresentation c σ
    let ht := continuous_restrictScalarsRep_kroneckerRepresentation b hc ct
    (Tr τ ht 1 N) = ((c φ).val^N).trace * (Tr σ ct 1 N) := by
  classical
  intro τ ht
  have two : (Tr τ ht 2 N) = ((c φ).val^N).trace * (Tr σ ct 2 N) := by
    rw [topTrace B U f j p n hcard hp x E b τ ht φ hφ,
      topTrace B U f j p n hcard hp x E b σ ct φ hφ,constantTensor_coinvariantTracePowers c σ (H) constantOn]
    ring
  have eq : (localSum τ N) = ((c φ).val^N).trace * (localSum σ N) := by
    rw [mul_finsum]
    apply finsum_congr
    intro y
    rw [finsum_eq_if,finsum_eq_if]
    by_cases div : residueDegree f y.val ∣ N
    · simp only [div,ite_true]
      have h := trace_kroneckerRepresentation c σ ((Fr y)^(N / residueDegree f y.val))
      simp only [map_pow,Units.val_pow_eq_pow_val,atFrob,← pow_mul,Nat.mul_div_cancel' div] at h
      change _ * _ = _ * (_ * _)
      rw [show ((τ (Fr y)).val ^ (N / residueDegree f y.val)).trace = _ from h]
      ring
    · simp [div]
  rw [coefficientCurve_closedTrace B U f j p n hcard hp x E b τ ht N pos,
    coefficientCurve_closedTrace B U f j p n hcard hp x E b σ ct N pos,two] at eq
  linear_combination -eq

end DimensionGrowth
