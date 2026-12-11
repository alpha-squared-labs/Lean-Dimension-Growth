/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightCoefficientScalarPowers
public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveFieldPointTraces

/-! The E-linear compact trace formula on a geometrically connected,
separated finite-type parameter scheme of any dimension. Pairing with
integral coefficient scalars and taking the field trace recovers the
E-linear identity; cohomological dimension gives the finite degree range. -/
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
  (b : Module.Basis (Fin d) ℚ_[2] E) {m : ℕ}
  (σ : EtaleFundamentalGroup U.obj x →* GL (Fin m) E) (hσ : Continuous (restrictScalarsRep b σ))
  (θ : E →+* ℂ)
local notation "Fr" y:arg => geometricFrobeniusFamily f x y
local notation "Cσ" τ:arg c:arg => restrictScalarsRepCoefficientSheaf B U x b τ c



variable [ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k (Alg k)))))]
  (a : ℕ) (dim : topologicalKrullDim U.obj ≤ a)
local notation "Tr" i:arg N:arg => coefficientCompactTracePower B U f j p n hcard x E b σ hσ (i) (N)
local notation "Z" i:arg => (coefficientCompactPolynomial B U f j p n hcard hp x E b σ hσ θ i).roots

include hp dim in
/-- The E-linear local and compact traces agree in every extension power. -/
theorem coefficient_closedTracePowers (N : ℕ) (hN : 0 < N) :
    ∑ᶠ (y : closedPoints U.obj) (_ : residueDegree f y.val ∣ N), (residueDegree f y.val : E) *
      ((σ (Fr y)).val ^ (N / residueDegree f y.val)).trace =
      ∑ i ∈ Finset.range (2*a+1), (-1:E)^i * Tr (i:ℤ) N := by
  have := compactSpace_etaleFundamentalGroup U.obj x
  let := padicIntAlgebraOfRat 2 E
  have hgc : GeometricallyConnected f :=
    (geometricallyConnected_iff_connectedSpace_baseChange k (Alg k) f).2 inferInstance
  set P := representationSheafConj B U x (restrictScalarsRep b σ) hσ
  set α := restrictScalarsScalarAlgHom b m
  refine eq_of_forall_trace_mul_eq (ℓ := 2) {c : E | ∃ c0 : conjIntegralSubring P α,
      ∃ c' : integralClosure ℤ_[2] E, (c0 : E) = c ∧ (c' : E) = c} ?_ _ _ ?_
  · intro e
    obtain ⟨t, ht, h1, h2⟩ := exists_smul_mem_conjIntegralSubring_padicIntegerRing P α e
    exact ⟨t, ht, ⟨t • e, h1⟩, ⟨t • e, h2⟩, rfl, rfl⟩
  rintro c ⟨c0, c', rfl, hc'⟩
  have hT := coefficientScalar_tracePowers (padicIntegerRingBasisOf b) B U x
    (modelRep b σ hσ) (continuous_modelRestrictScalarsRep b σ hσ) f j (Alg k) p n hcard hp hgc
    c' N hN.ne'
  have hL : Algebra.trace ℚ_[2] E ((c0 : E) *
      ∑ᶠ (y : closedPoints U.obj) (_ : residueDegree f y.val ∣ N), (residueDegree f y.val : E) *
        (((σ (geometricFrobeniusFamily f x y)).val) ^ (N / residueDegree f y.val)).trace) =
      ∑ᶠ (y : closedPoints U.obj) (_ : residueDegree f y.val ∣ N), (residueDegree f y.val : ℚ_[2]) *
        algebraMap ℤ_[2] ℚ_[2] (Algebra.trace ℤ_[2] (integralClosure ℤ_[2] E) (c' *
          ((modelRep b σ hσ (geometricFrobeniusFamily f x y)).val ^
            (N / residueDegree f y.val)).trace)) := by
    refine (map_finsum_residueDegree_dvd f ((Algebra.trace ℚ_[2] E).toAddMonoidHom.comp
      (AddMonoidHom.mulLeft (c0 : E))) _ N hN).trans
      (finsum_congr fun y => finsum_congr fun _ => ?_)
    change Algebra.trace ℚ_[2] E ((c0 : E) * ((residueDegree f y.val : E) * _)) = _
    rw [algebraMap_trace_padicIntegerRing b, MulMemClass.coe_mul, hc']
    have htr : ((((modelRep b σ hσ (geometricFrobeniusFamily f x y)).val ^
        (N / residueDegree f y.val)).trace : integralClosure ℤ_[2] E) : E) =
        (((σ (geometricFrobeniusFamily f x y)).val) ^ (N / residueDegree f y.val)).trace := by
      rw [← trace_map_modelRep_pow b σ hσ]
      exact AddMonoidHom.map_trace (algebraMap (integralClosure ℤ_[2] E) E) _
    rw [htr,
        show (residueDegree f y.val : E) = algebraMap ℚ_[2] E (residueDegree f y.val : ℚ_[2]) from
      (map_natCast _ _).symm, mul_left_comm, ← Algebra.smul_def, map_smul, smul_eq_mul]
  refine hL.trans (hT.trans ?_)
  rw [Finset.mul_sum, map_sum]
  let G := representationLAdicSheaf B U x (canonicalFiniteLocallyConstantAbelianSheafEquivalence B U x)
    (modelRestrictScalarsRep b σ hσ) (continuous_modelRestrictScalarsRep b σ hσ)
  let μ := representationLAdicSheafMap B U x (canonicalFiniteLocallyConstantAbelianSheafEquivalence B U x)
    (continuous_modelRestrictScalarsRep b σ hσ) (continuous_modelRestrictScalarsRep b σ hσ)
    (coefficientScalarRingHom (padicIntegerRingBasisOf b) m c') (fun g ↦
      coefficientScalarRingHom_commute (padicIntegerRingBasisOf b) m c' (modelRep b σ hσ g).val)
  let V (j' : ℤ) := LAdicSheaf.rationalGeometricCompactlySupportedCohomology B U 2 f j (Alg k) G j'
  let T (j' : ℤ) : V j' ⟶ V j' := ModuleCat.ofHom (LAdicSheaf.rationalCohomologyMap f j (Alg k) μ j' ∘ₗ
    (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B U 2 f j (Alg k) p n hcard G j').hom^N)
  refine (Marmon.rationalEulerTrace_eq_sum V T a (Deligne.arithmeticCompact_amplitude B U f j p n hcard hp G a dim)).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [mul_left_comm, show ((-1 : E) ^ i) = algebraMap ℚ_[2] E ((-1 : ℚ_[2]) ^ i) by simp,
    ← Algebra.smul_def, map_smul, smul_eq_mul]
  congr 1
  unfold coefficientCompactTracePower
  rw [show (c0 : E) = algebraMap (conjIntegralSubring P α) E c0 from rfl,
    trace_mul_trace_rationalGeometricCompactlySupportedFrobenius_pow (restrictScalarsRepCoefficientSheaf B U x b σ hσ) f j (Alg k) (i : ℤ) E
      (algebraMap_conjIntegralSubring_algebraMap _ _) p n hcard c0 N]
  exact (trace_rationalIntegralRingHom_restrictScalarsRep_eq_model B U x b σ hσ f j (Alg k) p n hcard
    c0 c' hc'.symm (i : ℤ) N).symm


include hp dim in
/-- At a specified complex embedding, the sum of the matrix power traces
at the actual extension-field points is the alternating compact power sum. -/
theorem coefficient_fieldPointTracePowers (L : Type) [Field L] [Finite L] [Algebra k L]
    (N : ℕ) (pos : 0 < N) (degree : Module.finrank k L = N) :
    ∑ᶠ v : fieldValuedPoints f L, (let y := topWeightClosedPointOfFieldPoint f L v
      θ (((σ (Fr y)).val ^ (N / residueDegree f y.val)).trace)) =
      Deligne.alternatingRootPowers a N (fun j' ↦ Z j') := by
  let W := fun y : closedPoints U.obj ↦ ((σ (Fr y)).val ^ (N / residueDegree f y.val)).trace
  let h := θ.toAddMonoidHom
  change ∑ᶠ v : fieldValuedPoints f L, h (W (topWeightClosedPointOfFieldPoint f L v)) = _
  rw [← h.map_finsum_of_injective θ.injective,fieldPoint_finsum_closedPoints,degree]
  simp only [nsmul_eq_mul,W]
  rw [coefficient_closedTracePowers B U f j p n hcard hp x E b σ hσ a dim N pos,map_sum,
    Deligne.alternatingRootPowers]
  apply Finset.sum_congr rfl
  intro i _
  change θ _ = _
  simp only [map_mul,map_pow,map_neg,map_one,
    coefficientCompact_powerSum B U f j p n hcard hp x E b σ hσ θ]

end DimensionGrowth
