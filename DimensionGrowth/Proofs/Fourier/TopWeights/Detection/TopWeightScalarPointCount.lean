/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightCompactScalarSummand
public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightResidueSpectrumRigidity
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightPureEndCurveStratum

/-! Detect the top Tate class through the point counts of the parameter
scheme, then carry it to its actual End-coefficient compact polynomial. -/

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

variable (B : BigEtaleSite.{0}) (X : B.Scheme) [IsNoetherian X.obj] [ConnectedSpace X.obj]
  {k : Type} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k))
  [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (j : CompactificationOf (Over.mk f)) (p n : ℕ) [Fact p.Prime] [CharP k p]
  (hcard : Fintype.card k = p^n) (hp : 2 ≠ p) (x : GeometricPoint X.obj) (ι : ℚ_[2] →+* ℂ)
local notation "unitRep" => (1 : EtaleFundamentalGroup X.obj x →* GL (Fin 1) ℚ_[2])
local notation "S" => LAdicSheaf.representationSheaf B X x (unitRep) continuous_const
local notation "Z" i:arg => (Deligne.arithmeticCompactPolynomial B X f j p n hcard hp ι (S) i).roots
local notation "F" i:arg => (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
  B X 2 f j (Alg k) p n hcard (S) i).hom

/-- For the scalar representation the compact power trace counts the actual
field-valued points in all positive extensions and in any dimension. -/
theorem scalarRepresentation_pointCountPowers (d : ℕ) (dim : topologicalKrullDim X.obj ≤ d)
    (L : Type) [Field L] [Fintype L] [Algebra k L] (m : ℕ) (degree : Module.finrank k L = m+1) :
    (Nat.card (fieldValuedPoints f L) : ℂ) = Deligne.alternatingRootPowers d (m+1) (fun i ↦ Z i) := by
  have : IsNoetherian (fieldExtensionScheme B X f L).obj := isNoetherian_fieldExtensionScheme B X f L
  classical
  let w (y : closedPoints X.obj) := LinearMap.trace ℚ_[2] _ ((LAdicSheaf.rationalStalkFrobenius B X 2 (S)
    y.val (finite_residueField f y.val y.property)) ^ ((m+1) / residueDegree f y.val))
  have one (y : closedPoints X.obj) : w y = 1 := by
    dsimp only [w]
    rw [trace_rationalStalkFrobenius_representationSheaf_pow B X x f (unitRep) continuous_const]
    simp
  calc
    _ = ι (∑ᶠ (y : closedPoints X.obj) (_ : residueDegree f y.val ∣ m+1), residueDegree f y.val • w y) := by
      let D := (closedPointsDegreeLE f (m+1)).filter (fun y ↦ residueDegree f y.val ∣ m+1)
      have mem (y : closedPoints X.obj) : y ∈ D ↔ residueDegree f y.val ∣ m+1 := by
        simp only [D,Finset.mem_filter,closedPointsDegreeLE,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
        exact ⟨And.right,fun h ↦ ⟨Nat.le_of_dvd (by omega) h,h⟩⟩
      rw [finsum_cond_eq_sum_of_cond_iff (t:=D) _ (fun _ ↦ (mem _).symm),natCard_fieldValuedPoints,degree]
      simp only [D,one,nsmul_one,map_sum,map_natCast,Nat.cast_sum]
    _ = _ := by
      rw [←compactFrobenius_extensionTracePowers B X f j p n hcard hp ι (S) L d dim m degree,
        @LAdicSheaf.finsum_rationalStalkFrobenius_fieldExtension B X 2 inferInstance
          (fun _ _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance)
          k _ f inferInstance inferInstance L _ _ _ inferInstance inferInstance (S)
          inferInstance inferInstance (m+1) degree (Nat.succ_ne_zero _)]
      simp only [nsmul_eq_mul,w]

omit [QuasiCompact f] [IsSeparated f] [Fact p.Prime] [CharP k p] in
/-- The trivial rank-one representation is lisse, of weight zero and
realizable over the chosen complex embedding in every dimension. -/
theorem scalarRepresentation_weights :
    (S).IsLisse ∧ LAdicSheaf.IsPointwiseMixedOfWeightLE B X 2 f (S) (p^n) ι 0 ∧
      LAdicSheaf.IsIotaRealizable B X 2 f (S) ι := by
  have one (y : closedPoints X.obj) (z : ℂ)
      (hz : (((unitRep) (geometricFrobeniusFamily f x y)).val.charpoly.map ι).IsRoot z) : ‖z‖ = 1 := by
    have e : z = 1 := by simpa [Matrix.charpoly_one,Polynomial.IsRoot.def,sub_eq_zero] using hz
    simp [e]
  have mix : IsPointwiseMixedOfWeightLE f x (p^n) ι 0 (unitRep) := fun y z hz ↦
    ⟨0,le_rfl,by simpa using one y z hz⟩
  have lc := LAdicSheaf.representationSheaf_isLisse B X x (unitRep) (by exact continuous_const)
  have realS := LAdicSheaf.isIotaRealizable_representationSheaf B X 2 f x (unitRep) continuous_const
    (unitSpectrum_realizable f x (unitRep) continuous_const ι one)
  have mS := (LAdicSheaf.isPointwiseMixedOfWeightLE_representationSheaf_iff B X 2 f x (unitRep)
    continuous_const (p^n) ι 0).mpr mix
  exact ⟨lc,mS,realS⟩

include hp ι in
/-- A square-root-saving point-count estimate, or any strictly smaller
exponential error, forces the Tate eigenvalue in the actual scalar H_c^(2d).
The geometric input is only the estimate for field-valued points. -/
theorem scalarRepresentation_tateEigenvalue_of_pointCounts (d : ℕ) (dim : topologicalKrullDim X.obj ≤ d)
    {C R : ℝ} (pos : 0 < R) (nonneg : 0 ≤ C) (radius : R < (Fintype.card k : ℝ)^d)
    (N : ℕ) (counts : ∀ (L : Type) [Field L] [Fintype L] [Algebra k L],
      ∀ m ≥ N, 0 < m → Module.finrank k L = m →
        ‖(Nat.card (fieldValuedPoints f L) : ℂ) - ((Fintype.card k : ℂ)^d)^m‖ ≤ C*R^m) :
    Module.End.HasEigenvalue (F ((2*d : ℕ) : ℤ)) ((Fintype.card k : ℚ_[2])^d) := by
  let T : ℂ := (Fintype.card k : ℂ)^d
  have normT : ‖T‖ = (Fintype.card k : ℝ)^d := by rw [norm_pow,Complex.norm_natCast]
  obtain ⟨lc,mS,realS⟩ := scalarRepresentation_weights B X f p n x ι
  have lower (a : ℕ) (ha : a < 2*d) : T ∉ (Z a) := by
    intro ht
    obtain ⟨w,le,eq⟩ := Deligne.arithmeticCompact_rootWeight B X f j p n hcard hp ι (S)
      0 lc mS realS a T (Polynomial.isRoot_of_mem_roots ht)
    have q : 1 < (Fintype.card k : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := k)
    rw [normT,←Real.rpow_natCast] at eq
    have ex := (Real.strictMono_rpow_of_base_gt_one q).injective eq
    have wEq : w = 2*(d:ℤ) := by exact_mod_cast (show (w:ℝ) = 2*(d:ℝ) by linarith)
    omega
  have mult := alternatingRootPowers_topMultiplicity_of_powerError d (fun i ↦ Z i) T lower pos nonneg
    (normT ▸ radius) (N+1) (fun m hm ↦ by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      obtain ⟨L,finiteL,deg⟩ := exists_intermediateField_finrank_eq k (Alg k) p (a+1)
      let : Fintype L := @Fintype.ofFinite _ (Module.finite_of_finite k)
      rw [←scalarRepresentation_pointCountPowers B X f j p n hcard hp x ι d dim L a deg]
      exact counts L (a+1) (by omega) (by omega) deg)
  have := Deligne.arithmeticCompact_finite B X f j p n hcard hp (S) ((2*d : ℕ):ℤ)
  have root : (Deligne.arithmeticCompactPolynomial B X f j p n hcard hp ι (S) ((2*d:ℕ):ℤ)).IsRoot T := Polynomial.isRoot_of_mem_roots (Multiset.count_pos.mp (by rw [mult]; decide))
  apply (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
  apply Polynomial.IsRoot.of_map (f := ι) _ ι.injective
  simpa only [map_pow,map_natCast,Deligne.arithmeticCompactPolynomial,T] using root

/-- A point count on an isomorphic arithmetic model gives the actual Tate
root with End coefficients in every embedding of their finite field. -/
theorem coefficientEnd_tateRoot_of_pointCountModel {Y : Scheme.{0}} (g : Y ⟶ Spec (.of k))
    (e : X.obj ≅ Y) (overBase : e.hom ≫ g = f) (d : ℕ) (dim : topologicalKrullDim X.obj ≤ d)
    {C R : ℝ} (pos : 0 < R) (nonneg : 0 ≤ C) (radius : R < (Fintype.card k : ℝ)^d)
    (N : ℕ) (counts : ∀ (L : Type) [Field L] [Fintype L] [Algebra k L],
      ∀ m ≥ N, 0 < m → Module.finrank k L = m →
        ‖(Nat.card (fieldValuedPoints g L) : ℂ) - ((Fintype.card k : ℂ)^d)^m‖ ≤ C*R^m)
    (E : Type) [Field E] [Algebra ℚ_[2] E] {l r : ℕ} (b : Module.Basis (Fin l) ℚ_[2] E)
    (ρ : EtaleFundamentalGroup X.obj x →* GL (Fin r) E) (hρ : Continuous (restrictScalarsRep b ρ))
    (rank : 0 < r) (θ : E →+* ℂ) :
    let T := kroneckerRepresentation (contragredient ρ) ρ
    let ctT := continuous_restrictScalarsRep_kroneckerRepresentation b
      (continuous_restrictScalarsRep_contragredient b hρ) hρ
    (Fintype.card k : ℂ)^d ∈ (coefficientCompactPolynomial B X f j p n hcard hp x E b T ctT θ (2*d:ℕ)).roots := by
  have : FiniteDimensional ℚ_[2] E := Module.Finite.of_basis b
  have back : e.inv ≫ f = g := by rw [←overBase,e.inv_hom_id_assoc]
  have iso (L : Type) [Field L] [Algebra k L] : fieldValuedPoints f L ≃ fieldValuedPoints g L :=
    { toFun := fun z ↦ ⟨z.val ≫ e.hom,by rw [Category.assoc,overBase,z.property]⟩
      invFun := fun z ↦ ⟨z.val ≫ e.inv,by rw [Category.assoc,back,z.property]⟩
      left_inv := fun z ↦ Subtype.ext (by simp)
      right_inv := fun z ↦ Subtype.ext (by simp) }
  have eig := scalarRepresentation_tateEigenvalue_of_pointCounts B X f j p n hcard hp x
    (θ.comp (algebraMap ℚ_[2] E)) d dim pos nonneg radius N
    (fun L _ _ _ m mN hm rank ↦ by rw [Nat.card_congr (iso L)]; exact counts L m mN hm rank)
  simpa only [Nat.cast_pow] using coefficientEnd_root_of_scalarEigenvalue B X f j p n hcard x hp E b ρ hρ rank
    (2*d:ℕ) ((Fintype.card k)^d) (by simpa only [Nat.cast_pow] using eig) θ

end DimensionGrowth
