/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveCoefficientWeights

/-! The top compact Frobenius of a locally pure coefficient system on a
smooth curve has exactly the Tate radius at the chosen embedding. -/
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


variable [SmoothOfRelativeDimension 1 f]
  [ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k (Alg k)))))]

/-- One unit-spectrum closed stalk of any residue degree forces every
E-linear compact degree-two root to have norm exactly the current field size. -/
theorem coefficientCompact_degreeTwo_radius (s : closedPoints U.obj)
    (unitAt : ∀ z, ((σ (Fr s)).val.charpoly.map θ).IsRoot z → ‖z‖ = 1)
    (z : ℂ) (hz : (coefficientCompactPolynomial B U f j p n hcard hp x E b σ ct θ 2).IsRoot z) :
    ‖z‖ = Fintype.card k := by
  let C := Cσ σ ct
  let := C.rationalCohomologyModule f j (Alg k) 2 E
  have := C.rationalCohomologyModule_isScalarTower f j (Alg k) 2 E (algebraMap_conjIntegralSubring_algebraMap _ _)
  have : FiniteDimensional ℚ_[2] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
      B U 2 f j (Alg k) C.toLAdicSheaf 2) := Deligne.arithmeticCompact_finite B U f j p n hcard hp C.toLAdicSheaf 2
  have : FiniteDimensional E (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
      B U 2 f j (Alg k) C.toLAdicSheaf 2) := Module.Finite.of_restrictScalars_finite ℚ_[2] E _
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[2] E).injective
  let F := C.rationalGeometricCompactlySupportedFrobenius f j (Alg k) 2 E p n hcard
  let H := (etaleFundamentalGroupMap f x).toMonoidHom.ker
  obtain ⟨φ,hφ⟩ := exists_etaleFundamentalGroupMap_eq_finiteFieldFrobenius_inv p n hcard f x (Alg k)
  obtain ⟨e,act⟩ := curveLinearCoinvariantsInput B U 2 k f j (Alg k) p n hcard hp x E b σ ct φ hφ
  let a := coinvariantsFrobenius H σ φ
  have eq : F = e.symm.conj (((p^n:ℕ):E) • a) := by
    ext v
    apply e.injective
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_symm,LinearEquiv.apply_symm_apply,LinearMap.smul_apply]
    exact act v
  change (F.charpoly.map θ).IsRoot z at hz
  rw [eq,LinearEquiv.charpoly_conj] at hz
  have qpos : 0 < p^n := by rw [← hcard]; exact Fintype.card_pos
  have hr := isRoot_charpoly_div_of_isRoot_charpoly_smul θ a (Nat.cast_ne_zero.mpr qpos.ne') hz
  have := finite_residueField f s.val s.property
  have hFr := inv_pow_mul_geometricFrobeniusFamily_mem_ker p n hcard f x s φ hφ
  have power := isRoot_charpoly_pow_of_isRoot_coinvariantsFrobenius H θ σ φ hFr hr
  have norm := unitAt _ power
  rw [norm_pow,← one_pow (residueDegree f s.val)] at norm
  have rad := (pow_left_inj₀ (norm_nonneg _) (by positivity) (residueDegree_pos f s.val s.property).ne').mp norm
  rw [map_natCast,norm_div,Complex.norm_natCast,div_eq_iff (Nat.cast_ne_zero.mpr qpos.ne'),one_mul,← hcard] at rad
  exact rad

/-- For a positive-rank system the scalar identity supplies the Tate root
in the actual E-linear polynomial used for the compact power sums. -/
theorem coefficientEnd_degreeTwo_tateRoot (pos : 0 < r) :
    let T := kroneckerRepresentation (contragredient σ) σ
    let hT := continuous_restrictScalarsRep_kroneckerRepresentation b
      (continuous_restrictScalarsRep_contragredient b ct) ct
    ((Fintype.card k : ℂ) ∈ (coefficientCompactPolynomial B U f j p n hcard hp x E b T hT θ 2).roots) := by
  intro T hT
  let C := Cσ T hT
  let := C.rationalCohomologyModule f j (Alg k) 2 E
  have := C.rationalCohomologyModule_isScalarTower f j (Alg k) 2 E (algebraMap_conjIntegralSubring_algebraMap _ _)
  have : FiniteDimensional ℚ_[2] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
      B U 2 f j (Alg k) C.toLAdicSheaf 2) := Deligne.arithmeticCompact_finite B U f j p n hcard hp C.toLAdicSheaf 2
  have : FiniteDimensional E (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
      B U 2 f j (Alg k) C.toLAdicSheaf 2) := Module.Finite.of_restrictScalars_finite ℚ_[2] E _
  let F := C.rationalGeometricCompactlySupportedFrobenius f j (Alg k) 2 E p n hcard
  have eig := curveCoefficientEnd_tateRoot B U 2 f j (Alg k) p n hcard hp x E b pos σ hT
  have root := (Module.End.hasEigenvalue_iff_isRoot_charpoly F (Fintype.card k : E)).mp eig
  have mapped := Polynomial.IsRoot.map θ root
  exact (Polynomial.mem_roots (F.charpoly_monic.map θ).ne_zero).mpr (by simpa only [map_natCast] using mapped)

end DimensionGrowth
