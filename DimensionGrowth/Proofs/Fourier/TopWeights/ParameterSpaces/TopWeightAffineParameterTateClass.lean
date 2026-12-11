/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightAffineHypersurfaceModel
public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightBirationalPointCounts
public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightHypersurfaceModelCount
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightPrincipalChartGeometry

/-! The actual Tate root on the endomorphism system of any smooth
geometrically connected affine parameter model, in every positive dimension. -/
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

/-- Over a fixed finite field, every geometrically integral affine parameter
variety has the leading term of its dimension and a square-root error along
all finite extensions. The constant may depend on the fixed variety. -/
theorem affineParameter_langWeil [IsDomain A] [Algebra.FiniteType k A] [IsDomain (Ω ⊗[k] A)]
    (d : ℕ) (dim : ringKrullDim A = (d+1:ℕ)) :
    ∃ C ≥ (0:ℝ), ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] (m : ℕ), Module.finrank k L = m →
      ‖(Nat.card (fieldValuedPoints (f) L) : ℂ) - ((Fintype.card k : ℂ)^(d+1))^m‖ ≤
        C*((Fintype.card k : ℝ)^d * Real.sqrt (Fintype.card k))^m := by
  obtain ⟨P,irr,dimH,g,h,ng,nh,⟨e⟩⟩ := affineParameter_hypersurfaceModel (k:=k) A d dim
  let I : Ideal (Poly k (d+2)) := Ideal.span {P}
  have iP := irreducible_of_geometric irr
  have : I.IsPrime := (Ideal.span_singleton_prime iP.ne_zero).mpr iP.prime
  obtain ⟨D,nD,compare⟩ := affineParameter_birationalCount g h ng nh d dim.le dimH.le e
  obtain ⟨C,nC,count⟩ := parameterHypersurface_ringCount P irr
  refine ⟨D+C,add_nonneg nD nC,fun L _ _ _ m rank ↦ ?_⟩
  let q : ℝ := Fintype.card k
  have qone : 1 ≤ q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α:=k)
  have card : (Fintype.card L : ℝ) = q^m := by
    dsimp only [q]
    exact_mod_cast ((Module.card_eq_pow_finrank (K:=k) (V:=L)).trans (congrArg (Fintype.card k ^ ·) rank))
  have hdiff := compare L
  rw [card,←pow_mul,Nat.mul_comm,pow_mul] at hdiff
  have absorb : (q^d)^m ≤ (q^d * Real.sqrt q)^m := pow_le_pow_left₀ (by positivity)
    (le_mul_of_one_le_right (by positivity) ((Real.one_le_sqrt).mpr qone)) m
  let H := Poly k (d+2) ⧸ I
  have points : Nat.card (fieldValuedPoints (f) L) = Nat.card (A →ₐ[k] L) := Nat.card_congr Spec.homEquivAlgHom
  rw [points,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Nat.card (H →ₐ[k] L) : ℂ) _).trans
    (add_le_add (hdiff.trans (mul_le_mul_of_nonneg_left absorb nD)) (count L m rank))

omit [Fintype k] in
/-- Smoothness and geometric connectedness supply the integral coordinate
rings, finite type and dimension needed for arithmetic point counts. -/
theorem smoothAffineParameter_geometry (d : ℕ) [SmoothOfRelativeDimension d (f)]
    [ConnectedSpace (Spec (.of A))] [ConnectedSpace ↥(geo)] :
    IsDomain A ∧ Algebra.FiniteType k A ∧ IsDomain (Ω ⊗[k] A) ∧ ringKrullDim A = d := by
  have : Smooth (f) := SmoothOfRelativeDimension.smooth d (f)
  have : IsDomain A := (affine_isIntegral_iff (.of A)).mp (Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (f))
  have : Algebra.FiniteType k A := RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp
    (inferInstance : LocallyOfFiniteType (f)))
  let G := Ω ⊗[k] A
  let e : Ω ⊗[k] A ≃ₐ[Ω] G := AlgEquiv.refl
  have pb := AffineEtaleStalk.etaleChartBasePullback e
  have : ConnectedSpace (Spec (.of G)) := (Scheme.homeoOfIso pb.isoPullback).connectedSpace_iff.mpr inferInstance
  have : Smooth (Spec.algebraMap Ω G) := MorphismProperty.of_isPullback pb inferInstanceAs (Smooth (f))
  have : IsDomain G := (affine_isIntegral_iff (.of G)).mp (Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (Spec.algebraMap Ω G))
  have : Nonempty (Spec (.of A)) := ConnectedSpace.toNonempty
  exact ⟨inferInstance,inferInstance,inferInstance,(PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim A).symm.trans
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field d (f))⟩

/-- On a smooth geometrically connected affine model, the point estimate
follows from its algebraic hypotheses in every positive dimension. -/
theorem smoothAffineParameter_pointCounts (d : ℕ) [SmoothOfRelativeDimension (d+1) (f)]
    [ConnectedSpace (Spec (.of A))] [ConnectedSpace ↥(geo)] :
    ∃ C ≥ (0:ℝ), ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] (m : ℕ), Module.finrank k L = m →
      ‖(Nat.card (fieldValuedPoints (f) L) : ℂ) - ((Fintype.card k : ℂ)^(d+1))^m‖ ≤
        C*((Fintype.card k : ℝ)^d * Real.sqrt (Fintype.card k))^m := by
  obtain ⟨dom,finite,geometric,dim⟩ := smoothAffineParameter_geometry (k:=k) A (d+1)
  exact affineParameter_langWeil A d dim

variable (B : BigEtaleSite.{0}) (U : B.Scheme) [IsNoetherian U.obj] [ConnectedSpace U.obj]
  (π : U.obj ⟶ Spec (.of k)) [LocallyOfFiniteType π] [QuasiCompact π] [IsSeparated π]

/-- For an arbitrary smooth geometrically connected affine stratum of
positive dimension, the actual End-coefficient polynomial in compact top
degree has the eigenvalue q^(d+1), for each coefficient embedding. -/
theorem affineParameter_endTateRoot (d : ℕ) [SmoothOfRelativeDimension (d+1) π]
    (e : U.obj ≅ Spec (.of A)) (overBase : e.hom ≫ (f) = π) [ConnectedSpace ↥(geo)]
    (j : CompactificationOf (Over.mk π)) (p n : ℕ) [Fact p.Prime] [CharP k p]
    (card : Fintype.card k = p^n) (hp : 2 ≠ p) (x : GeometricPoint U.obj)
    (E : Type) [Field E] [Algebra ℚ_[2] E] {l r : ℕ} (b : Module.Basis (Fin l) ℚ_[2] E)
    (ρ : EtaleFundamentalGroup U.obj x →* GL (Fin r) E)
    (ct : Continuous (restrictScalarsRep b ρ)) (pos : 0 < r) (θ : E →+* ℂ) :
    let T := kroneckerRepresentation (contragredient ρ) ρ
    let ctT := continuous_restrictScalarsRep_kroneckerRepresentation b
      (continuous_restrictScalarsRep_contragredient b ct) ct
    (Fintype.card k : ℂ)^(d+1) ∈ (coefficientCompactPolynomial B U π j p n card hp x E b T ctT θ (2*(d+1):ℕ)).roots := by
  have : ConnectedSpace (Spec (.of A)) := (Scheme.homeoOfIso e).connectedSpace_iff.mp inferInstance
  have back : e.inv ≫ π = (f) := by rw [←overBase,e.inv_hom_id_assoc]
  have : SmoothOfRelativeDimension (d+1) (f) := by
    rw [←back]
    simpa only [Nat.zero_add] using (inferInstance : SmoothOfRelativeDimension (0+(d+1)) (e.inv ≫ π))
  obtain ⟨C,nonneg,count⟩ := smoothAffineParameter_pointCounts (k:=k) A d
  let q : ℝ := Fintype.card k
  have hq : 1 < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α:=k)
  have hpos : 0 < q := zero_lt_one.trans hq
  have : Nonempty U.obj := ConnectedSpace.toNonempty
  exact coefficientEnd_tateRoot_of_pointCountModel B U π j p n card hp x (f) e overBase (d+1)
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field (d+1) π).le
    (mul_pos (pow_pos hpos d) (Real.sqrt_pos.mpr hpos)) nonneg
    (by rw [pow_succ]; exact mul_lt_mul_of_pos_left ((Real.sqrt_lt' hpos).mpr (by nlinarith)) (pow_pos hpos d))
    0 (fun L _ _ _ m _ _ rank ↦ count L m rank) E b ρ ct pos θ

end DimensionGrowth
