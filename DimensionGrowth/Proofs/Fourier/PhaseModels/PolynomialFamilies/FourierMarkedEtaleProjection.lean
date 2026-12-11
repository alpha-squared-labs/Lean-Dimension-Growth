/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveDenseParameter
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricPhase
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-! Finite étale coordinate projections which retain a prescribed polynomial
phase as one of the affine coordinates. The source chart lies in any specified
nonempty principal open, and is the full inverse image of the target chart. -/

@[expose] public noncomputable section
open MvPolynomial AlgebraicGeometry CategoryTheory
open scoped TensorProduct
namespace DimensionGrowth
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Rank of the actual tensor fibre over every field-valued point,
including points whose residue field is transcendental over the ground field. -/
def fieldFibreDegree {R B : Type} [CommRing R] [CommRing B] (f : R →+* B) (d : ℕ) : Prop :=
  letI := f.toAlgebra
  ∀ (L : Type) [Field L] [Algebra R L], Module.finrank L (L ⊗[R] B) = d

theorem finiteFlat_fieldFibreDegree {R B : Type} [CommRing R] [IsDomain R] [CommRing B]
    [Algebra R B] [Module.Finite R B] [Module.Flat R B] :
    ∀ (L : Type) [Field L] [Algebra R L], Module.finrank L (L ⊗[R] B) = Module.finrank R B := by
  intro L _ _
  let z : PrimeSpectrum L := ⟨⊥,Ideal.isPrime_bot⟩
  let x := PrimeSpectrum.comap (algebraMap R L) z
  calc
    _ = Module.rankAtStalk (L ⊗[R] B) z := by simp [Module.rankAtStalk_eq_finrank_of_free]
    _ = Module.rankAtStalk B x := Module.rankAtStalk_baseChange z
    _ = _ := (Module.rankAtStalk_eq x).trans (Ideal.finrank_fiber_eq_finrank x.asIdeal)

/-- Clearing a denominator on the target realizes the given coordinate map
on the two principal opens by the canonical map of localizations. -/
theorem finiteEtale_coordinateChart {k A : Type} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] {e : ℕ} (y : Fin e → A) (h : A) (nh : h ≠ 0)
    (F : Type) [Field F] [Algebra k F] [Algebra A F] [IsScalarTower k A F] [IsFractionRing A F]
    (ind : AlgebraicIndependent k (algebraMap A F ∘ y))
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range (algebraMap A F ∘ y))) F] :
    ∃ g : Poly k e, g ≠ 0 ∧ h ∣ aeval y g ∧ aeval y g ≠ 0 ∧
      let φ := (aeval (R := k) y).toRingHom
      let f := IsLocalization.Away.map (Localization.Away g) (Localization.Away (φ g)) φ g
      f.Finite ∧ f.Etale ∧ fieldFibreDegree f
        (Module.finrank (IntermediateField.adjoin k (Set.range (algebraMap A F ∘ y))) F) := by
  let R := Poly k e
  let K := IntermediateField.adjoin k (Set.range (algebraMap A F ∘ y))
  let x := algebraMap A F ∘ y
  let z (i : Fin e) : K := ⟨x i,IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩
  let φ : R →ₐ[k] A := aeval y
  let ι := IsScalarTower.toAlgHom k A F
  have comp : ι.comp φ = aeval x := by ext i; simp [x,φ,ι,Function.comp_def]
  have compK : K.val.comp (aeval z) = aeval x := by ext i; simp [z]
  have inj : Function.Injective φ := fun a b eq ↦ ind (by
    rw [← comp]; exact congrArg ι eq)
  let : Algebra R A := φ.toRingHom.toAlgebra
  let : Algebra R K := (aeval z).toRingHom.toAlgebra
  let : Algebra R F := (aeval x).toRingHom.toAlgebra
  have : IsScalarTower R A F := .of_algebraMap_eq' (congrArg AlgHom.toRingHom comp).symm
  have : IsScalarTower R K F := .of_algebraMap_eq' (congrArg AlgHom.toRingHom compK).symm
  have : IsScalarTower k R A := .of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b eq ↦
    ind (by rw [← compK]; exact congrArg K.val eq)
  have : IsFractionRing R K := IsFractionRing.of_field R K fun v ↦ by
    obtain ⟨a,b,eq⟩ := (IntermediateField.mem_adjoin_range_iff k x v.val).mp v.property
    refine ⟨a,b,Subtype.ext ?_⟩
    change (v : F) = (K.val.comp (aeval z)) a / (K.val.comp (aeval z)) b
    rwa [compK]
  have : Algebra.IsAlgebraic R K := IsLocalization.isAlgebraic _ (nonZeroDivisors R)
  have : Algebra.IsAlgebraic R F := .trans R K F
  have : Algebra.IsAlgebraic R A := .of_injective (IsScalarTower.toAlgHom R A F) (IsFractionRing.injective A F)
  have : Algebra.FiniteType R A := Algebra.FiniteType.of_restrictScalars_finiteType k R A
  let := FractionRing.liftAlgebra R (FractionRing A)
  let := FractionRing.isScalarTower_liftAlgebra R (FractionRing A)
  have : Algebra.IsSeparable (FractionRing R) (FractionRing A) :=
    CurveInterpolation.separable_fractionRing_of_models (P := R) (R := A) (K := K) (F := F)
  obtain ⟨g,ng,div,finite,etale⟩ := CurveInterpolation.genericallySeparable_finiteEtaleInside (R := R) h nh
  refine ⟨g,ng,div,inj.ne (by simpa using ng),?_⟩
  let E := IsLocalization.Away.tensorRightEquiv (R := R) (A := Localization.Away g) A (r := g)
  let f := IsLocalization.Away.map (Localization.Away g) (Localization.Away (φ g)) φ.toRingHom g
  have agree : f = E.toRingEquiv.toRingHom.comp (algebraMap (Localization.Away g) (Localization.Away g ⊗[R] A)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    apply RingHom.ext
    intro a
    change f (algebraMap R (Localization.Away g) a) = _
    simp only [f,IsLocalization.Away.map,IsLocalization.map_eq]
    change _ = E (algebraMap (Localization.Away g) _ (algebraMap R (Localization.Away g) a))
    rw [← IsScalarTower.algebraMap_apply,IsScalarTower.algebraMap_apply R A (Localization.Away g ⊗[R] A),E.commutes]
    rfl
  have fin : f.Finite := agree ▸ (RingHom.Finite.of_surjective _ E.surjective).comp
    (RingHom.finite_algebraMap.mpr finite)
  have et : f.Etale := agree ▸ RingHom.Etale.stableUnderComposition _ _
    (RingHom.etale_algebraMap.mpr etale) (RingHom.Etale.of_bijective E.bijective)
  refine ⟨fin,et,?_⟩
  let L := Localization.Away g
  let B := Localization.Away (φ g)
  let := f.toAlgebra
  have : IsDomain L := IsLocalization.Away.isDomain _ ng
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors ng))
  have : Module.Finite L B := RingHom.finite_algebraMap.mp fin
  have : Algebra.Etale L B := RingHom.etale_algebraMap.mp et
  let eL : (L ⊗[R] A) ≃ₐ[L] B :=
    AlgEquiv.ofCommutes E.toRingEquiv (fun a ↦ (DFunLike.congr_fun agree a).symm)
  have eq : Module.finrank L B = Module.finrank K F :=
    eL.toLinearEquiv.finrank_eq.symm.trans ((TensorProduct.isBaseChange R A L).finrank_eq.trans
      (IsFractionRing.finrank_eq R K A F).symm)
  intro Ω _ _
  exact (finiteFlat_fieldFibreDegree (R := L) (B := B) Ω).trans eq

end DimensionGrowth
