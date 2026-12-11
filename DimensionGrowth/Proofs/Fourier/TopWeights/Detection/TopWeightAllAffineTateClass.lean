/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightAffineParameterTateClass

/-! The top Tate root for affine strata in all dimensions, including zero. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Matrix MvPolynomial Stacks.EtaleCohomology
open scoped TensorProduct
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {k : Type} [Field k] [Fintype k] (A : Type) [CommRing A] [Algebra k A]
local notation "f" => Spec.algebraMap k A
local notation "Ω" => Alg k
local notation "geo" => pullback (f) (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))


omit [Fintype k] in
/-- A geometrically integral zero-dimensional affine variety is the base
point itself. All finite arithmetic extensions therefore have one point. -/
theorem affineParameter_zeroDim_count [IsDomain A] [Algebra.FiniteType k A] [IsDomain (Ω ⊗[k] A)]
    (dim : ringKrullDim A = 0) (L : Type) [Field L] [Algebra k L] :
    Nat.card (fieldValuedPoints (f) L) = 1 := by
  let F := FractionRing A
  have d := (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{0,0,0,0} k A F).1
  rw [dim] at d
  have degree : Algebra.trdeg k F = 0 := Cardinal.toENat_eq_zero.mp (WithBot.coe_injective d.symm)
  have : Algebra.IsAlgebraic k F := trdeg_eq_zero_iff.mp degree
  have : Algebra.IsIntegral k A := ⟨fun a ↦ (isIntegral_algHom_iff (IsScalarTower.toAlgHom k A F)
    (IsFractionRing.injective A F)).mp (Algebra.IsIntegral.isIntegral _)⟩
  have : Module.Finite k A := Algebra.IsIntegral.finite
  have finrank : Module.finrank Ω (Ω ⊗[k] A) = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr IsAlgClosed.algebraMap_bijective_of_isIntegral
  rw [Module.finrank_baseChange] at finrank
  let e : k ≃ₐ[k] A := AlgEquiv.ofBijective (Algebra.ofId k A) (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp finrank)
  let equiv : fieldValuedPoints (f) L ≃ (k →ₐ[k] L) := Spec.homEquivAlgHom.trans (AlgEquiv.arrowCongr e.symm (.refl : L ≃ₐ[k] L))
  rw [Nat.card_congr equiv]
  exact Nat.card_unique

variable (B : BigEtaleSite.{0}) (U : B.Scheme) [IsNoetherian U.obj] [ConnectedSpace U.obj]
  (π : U.obj ⟶ Spec (.of k)) [LocallyOfFiniteType π] [QuasiCompact π] [IsSeparated π]


omit [AlgebraicGeometry.IsNoetherian U.obj] [LocallyOfFiniteType π] [QuasiCompact π] [IsSeparated π] in
/-- In all dimensions, the point counts of an isomorphic smooth
geometrically connected affine model have a strictly smaller error radius. -/
theorem affineParameter_pointCountRadius (d : ℕ) [SmoothOfRelativeDimension d π]
    (e : U.obj ≅ Spec (.of A)) (overBase : e.hom ≫ (f) = π) [ConnectedSpace ↥(geo)] :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ R < (Fintype.card k:ℝ)^d ∧
      ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] (m : ℕ), Module.finrank k L = m →
        ‖(Nat.card (fieldValuedPoints π L) : ℂ) - ((Fintype.card k : ℂ)^d)^m‖ ≤ C*R^m := by
  have : ConnectedSpace (Spec (.of A)) := (Scheme.homeoOfIso e).connectedSpace_iff.mp inferInstance
  have back : e.inv ≫ π = (f) := by rw [←overBase,e.inv_hom_id_assoc]
  have : SmoothOfRelativeDimension d (f) := by
    rw [←back]
    simpa only [Nat.zero_add] using (inferInstance : SmoothOfRelativeDimension (0+d) (e.inv ≫ π))
  have points (L : Type) [Field L] [Algebra k L] :
      Nat.card (fieldValuedPoints π L) = Nat.card (fieldValuedPoints (f) L) := by
    apply Nat.card_congr
    exact { toFun := fun z ↦ ⟨z.val ≫ e.hom,by rw [Category.assoc,overBase,z.property]⟩
            invFun := fun z ↦ ⟨z.val ≫ e.inv,by rw [Category.assoc,back,z.property]⟩
            left_inv := fun z ↦ Subtype.ext (by simp)
            right_inv := fun z ↦ Subtype.ext (by simp) }
  cases d with
  | zero =>
    obtain ⟨dom,finite,geometric,dim⟩ := smoothAffineParameter_geometry (k:=k) A 0
    refine ⟨0,1/2,le_rfl,by norm_num,by norm_num,fun L _ _ _ m _ ↦ ?_⟩
    rw [points,affineParameter_zeroDim_count A (by simpa using dim) L]
    simp
  | succ d =>
    obtain ⟨C,hC,count⟩ := smoothAffineParameter_pointCounts (k:=k) A d
    let q : ℝ := Fintype.card k
    have hq : 1 < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α:=k)
    have pos : 0 < q := zero_lt_one.trans hq
    refine ⟨C,q^d * Real.sqrt q,hC,mul_pos (pow_pos pos d) (Real.sqrt_pos.mpr pos),?_,fun L _ _ _ m rank ↦ ?_⟩
    · rw [pow_succ]
      exact mul_lt_mul_of_pos_left ((Real.sqrt_lt' pos).mpr (by nlinarith)) (pow_pos pos d)
    · rw [points]
      exact count L m rank

/-- The rational scalar representation contributes the actual Tate
eigenvalue in degree 2d on a smooth geometrically connected affine model. -/
theorem affineParameter_scalarTateEigenvalue (d : ℕ) [SmoothOfRelativeDimension d π]
    (e : U.obj ≅ Spec (.of A)) (overBase : e.hom ≫ (f) = π) [ConnectedSpace ↥(geo)]
    (j : CompactificationOf (Over.mk π)) (p n : ℕ) [Fact p.Prime] [CharP k p]
    (card : Fintype.card k = p^n) (hp : 2 ≠ p) (x : GeometricPoint U.obj) (ι : ℚ_[2] →+* ℂ) :
    let ρ := (1 : EtaleFundamentalGroup U.obj x →* GL (Fin 1) ℚ_[2])
    let S := LAdicSheaf.representationSheaf B U x ρ continuous_const
    Module.End.HasEigenvalue (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
      B U 2 π j Ω p n card S (2*d:ℕ)).hom ((Fintype.card k : ℚ_[2])^d) := by
  obtain ⟨C,R,nC,pR,lt,count⟩ := affineParameter_pointCountRadius A B U π d e overBase
  have : Nonempty U.obj := ConnectedSpace.toNonempty
  exact scalarRepresentation_tateEigenvalue_of_pointCounts B U π j p n card hp x ι d
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field d π).le pR nC lt 0
    (fun L _ _ _ m _ _ rank ↦ count L m rank)

/-- For an arbitrary smooth geometrically connected affine stratum of
any dimension d, the actual End-coefficient polynomial in compact top
degree has the eigenvalue q^d, for each coefficient embedding. -/
theorem affineParameter_endTateRoot_allDimensions (d : ℕ) [SmoothOfRelativeDimension d π]
    (e : U.obj ≅ Spec (.of A)) (overBase : e.hom ≫ (f) = π) [ConnectedSpace ↥(geo)]
    (j : CompactificationOf (Over.mk π)) (p n : ℕ) [Fact p.Prime] [CharP k p]
    (card : Fintype.card k = p^n) (hp : 2 ≠ p) (x : GeometricPoint U.obj)
    (E : Type) [Field E] [Algebra ℚ_[2] E] {l r : ℕ} (b : Module.Basis (Fin l) ℚ_[2] E)
    (ρ : EtaleFundamentalGroup U.obj x →* GL (Fin r) E)
    (ct : Continuous (restrictScalarsRep b ρ)) (pos : 0 < r) (θ : E →+* ℂ) :
    let T := kroneckerRepresentation (contragredient ρ) ρ
    let ctT := continuous_restrictScalarsRep_kroneckerRepresentation b
      (continuous_restrictScalarsRep_contragredient b ct) ct
    (Fintype.card k : ℂ)^d ∈ (coefficientCompactPolynomial B U π j p n card hp x E b T ctT θ (2*d:ℕ)).roots := by
  have : FiniteDimensional ℚ_[2] E := Module.Finite.of_basis b
  have scalar := affineParameter_scalarTateEigenvalue A B U π d e overBase j p n card hp x
    (θ.comp (algebraMap ℚ_[2] E))
  simpa only [Nat.cast_pow] using coefficientEnd_root_of_scalarEigenvalue B U π j p n card x hp E b ρ ct pos
    (2*d:ℕ) (Fintype.card k^d) (by simpa only [Nat.cast_pow] using scalar) θ

end DimensionGrowth
