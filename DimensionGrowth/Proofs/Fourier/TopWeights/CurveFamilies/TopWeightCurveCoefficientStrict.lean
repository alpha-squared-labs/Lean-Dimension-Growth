/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveConstantTensorTrace
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightPowerProductRoots

/-! Recover the degree-one weight bound at one chosen embedding by undoing
the geometrically constant twist furnished by a rational closed point. -/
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


local notation "Z" ρ:arg h:arg => (coefficientCompactPolynomial B U f j p n hcard hp x E b ρ h θ 1).roots
local notation "Tr" ρ:arg h:arg N:arg => coefficientCompactTracePower B U f j p n hcard x E b ρ h 1 N

omit [FiniteDimensional ℚ_[2] E] in
/-- The power sums of the full E-linear compact spectrum are the actual compact traces. -/
theorem coefficientCompact_powerSum (a : ℤ) (N : ℕ) :
    ((coefficientCompactPolynomial B U f j p n hcard hp x E b σ ct θ a).roots.map (· ^ N)).sum =
      θ (coefficientCompactTracePower B U f j p n hcard x E b σ ct a N) := by
  let C := Cσ σ ct
  let := C.rationalCohomologyModule f j (Alg k) a E
  have := C.rationalCohomologyModule_isScalarTower f j (Alg k) a E (algebraMap_conjIntegralSubring_algebraMap _ _)
  have : FiniteDimensional ℚ_[2] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
      B U 2 f j (Alg k) C.toLAdicSheaf a) := Deligne.arithmeticCompact_finite B U f j p n hcard hp C.toLAdicSheaf a
  have : FiniteDimensional E (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
      B U 2 f j (Alg k) C.toLAdicSheaf a) := Module.Finite.of_restrictScalars_finite ℚ_[2] E _
  exact (map_trace_pow_eq_sum_roots_map_pow θ
    (C.rationalGeometricCompactlySupportedFrobenius f j (Alg k) a E p n hcard) N).symm

variable [SmoothOfRelativeDimension 1 f] [IsAffine U.obj]
  [ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k (Alg k)))))]

include agree in
/-- Along the selected embedding only the chosen stalk must have radius
one. At the other embeddings the system may have arbitrary pure weights.
On a smooth geometrically connected affine curve with a rational point its
actual compact H¹ roots at that embedding have norm at most √q. -/
theorem coefficientPure_degreeOne_strictAtEmbedding (rank : 0 < r)
    (s : closedPoints U.obj) (one : residueDegree f s.val = 1)
    (pure : ∀ e : E →+* ℂ, (∀ c, e (algebraMap ℚ_[2] E c) = ι c) →
      ∃ R : ℝ, 0 < R ∧ ∀ y z, ((σ (Fr y)).val.charpoly.map e).IsRoot z → ‖z‖ = R ^ residueDegree f y.val)
    (unitAt : ∀ z, ((σ (Fr s)).val.charpoly.map θ).IsRoot z → ‖z‖ = 1)
    (z : ℂ) (hz : z ∈ (Z σ ct)) : ‖z‖ ≤ Real.sqrt (Fintype.card k) ∧ ‖z‖ < Fintype.card k := by
  classical
  by_cases nz : z = 0
  · subst z
    simp only [norm_zero]
    exact ⟨Real.sqrt_nonneg _,by exact_mod_cast Fintype.card_pos (α := k)⟩
  obtain ⟨c,hc,trivialC,constantF,strict⟩ := coefficientCompact_rationalStalkTwist B U f j p n hcard hp x E b σ ct ι θ agree s one pure
  let φ := Fr s
  let D := contragredient c
  let T := kroneckerRepresentation D σ
  have hd := continuous_restrictScalarsRep_contragredient b hc
  have ht := continuous_restrictScalarsRep_kroneckerRepresentation b hd ct
  have φF : etaleFundamentalGroupMap f x φ = (finiteFieldFrobenius p n hcard (x.map f))⁻¹ := by
    have := finite_residueField f s.val s.property
    rw [show φ = Fr s from rfl,etaleFundamentalGroupMap_geometricFrobeniusFamily p n hcard f x s,one,pow_one]
  have cφ : c φ = σ φ := by simpa only [one,pow_one] using constantF s
  have dualCong {g h : EtaleFundamentalGroup U.obj x} (eq : c g = c h) : D g = D h := by
    apply Units.ext
    simp only [D,contragredient_val,eq]
  have noGeom : ∀ h ∈ (etaleFundamentalGroupMap f x).toMonoidHom.ker, D h = 1 :=
    fun h hh ↦ (dualCong ((trivialC h hh).trans (map_one c).symm)).trans (map_one D)
  have atFrob (y : closedPoints U.obj) : D (Fr y) = D φ ^ residueDegree f y.val := by
    rw [← map_pow]
    apply dualCong
    rw [map_pow,cφ,constantF]
  let A := ((D φ).val.charpoly.map θ).roots
  have cardA : A.card = r := by
    rw [IsAlgClosed.card_roots_eq_natDegree,Polynomial.natDegree_map,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  obtain ⟨α,hα⟩ := Multiset.card_pos_iff_exists_mem.mp (cardA ▸ rank : 0 < A.card)
  have normA : ‖α‖ = 1 := by
    change α ∈ ((D φ).val.charpoly.map θ).roots at hα
    rw [show (D φ).val = (c φ)⁻¹.valᵀ from contragredient_val c φ,cφ,Matrix.charpoly_transpose,Matrix.coe_units_inv,
      roots_map_charpoly_inv θ (σ φ).isUnit] at hα
    obtain ⟨t,mem,rfl⟩ := Multiset.mem_map.mp hα
    rw [norm_inv,unitAt t (Polynomial.isRoot_of_mem_roots mem),inv_one]
  have sums (N : ℕ) (pos : 0 < N) : ((Z T ht).map (· ^ N)).sum =
      (A.map (·^N)).sum * ((Z σ ct).map (· ^ N)).sum := by
    rw [coefficientCompact_powerSum B U f j p n hcard hp x E b T ht θ 1,
      coefficientCompact_powerSum B U f j p n hcard hp x E b σ ct θ 1,
      constantTensor_compactDegreeOneTrace B U f j p n hcard hp x E b σ ct D hd noGeom φ φF atFrob N pos,
      map_mul,map_trace_pow_eq_sum_roots θ (D φ).val N]
  have hn : α ≠ 0 := norm_pos_iff.mp (by rw [normA]; norm_num)
  have h := mem_roots_of_powerSumProduct A (Z σ ct) (Z T ht) sums hα hz (mul_ne_zero hn nz)
  simpa only [norm_mul,normA,one_mul] using strict (α*z) (Polynomial.isRoot_of_mem_roots h)

include agree in
/-- At the original embedding the two blocks have the same weight. Their
weights at every other extension of the embedding are independent. -/
theorem coefficientHom_degreeOne_strictAtEmbedding {t : ℕ}
    (τ : EtaleFundamentalGroup U.obj x →* GL (Fin t) E) (hτ : Continuous (restrictScalarsRep b τ))
    (rpos : 0 < r) (tpos : 0 < t) (s : closedPoints U.obj) (one : residueDegree f s.val = 1)
    (blocks : ∀ e : E →+* ℂ, (∀ c, e (algebraMap ℚ_[2] E c) = ι c) →
      ∃ R S : ℝ, 0 < R ∧ 0 < S ∧
        (∀ y z, ((σ (Fr y)).val.charpoly.map e).IsRoot z → ‖z‖ = R ^ residueDegree f y.val) ∧
        (∀ y z, ((τ (Fr y)).val.charpoly.map e).IsRoot z → ‖z‖ = S ^ residueDegree f y.val))
    (same : ∃ R : ℝ, 0 < R ∧
      (∀ z, ((σ (Fr s)).val.charpoly.map θ).IsRoot z → ‖z‖ = R) ∧
      (∀ z, ((τ (Fr s)).val.charpoly.map θ).IsRoot z → ‖z‖ = R))
    (z : ℂ) (hz : z ∈ (Z (kroneckerRepresentation (contragredient σ) τ)
      (continuous_restrictScalarsRep_kroneckerRepresentation b (continuous_restrictScalarsRep_contragredient b ct) hτ))) :
    ‖z‖ ≤ Real.sqrt (Fintype.card k) ∧ ‖z‖ < Fintype.card k := by
  refine coefficientPure_degreeOne_strictAtEmbedding B U f j p n hcard hp x E b _ _ ι θ agree
    (Nat.mul_pos rpos tpos) s one ?_ ?_ z hz
  · intro e he
    obtain ⟨R,S,hR,hS,radiusA,radiusB⟩ := blocks e he
    refine ⟨S/R,div_pos hS hR,fun y v hv ↦ ?_⟩
    rw [div_pow]
    exact matrixHom_root_norm e σ τ (Fr y) (pow_pos hR _) (pow_pos hS _) (radiusA y) (radiusB y) hv
  · obtain ⟨R,hR,radiusA,radiusB⟩ := same
    intro v hv
    simpa only [div_self hR.ne'] using matrixHom_root_norm θ σ τ (Fr s) hR hR radiusA radiusB hv

end DimensionGrowth
