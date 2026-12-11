/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineDirectImageSupport
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorConstructible
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.EventualFibreDimension
import Mathlib.RingTheory.KrullDimension.Polynomial
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.SpecializationChainInFibre
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ModuleTensor.InverseImageKFlat
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ModuleForgetBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleAbelianStalkBaseChange

/-! Support of the normalized smooth pullback and pairing-kernel twist in
the vector Fourier transform. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.ArtinSchreier
  Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 240000

/-- The dimension of a point increases by at most the fibre dimension, with
both residue transcendence degrees computed over the same ground field. -/
theorem residueTrdeg_le_of_fibreDim (k : Type) [Field k] {X Y : Scheme.{0}}
    (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g] (f : X ⟶ Y) [LocallyOfFiniteType f]
    (m : ℕ) (dim : ∀ y, topologicalKrullDim (f.fiber y) ≤ m) (x : X) :
    residueTrdeg k (f ≫ g) x ≤ residueTrdeg k g (f x) + m := by
  let : Algebra k (Y.residueField (f x)) := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ Y.Γevaluation (f x)).hom.toAlgebra
  let : Algebra k (X.residueField x) := ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ g).appTop ≫ X.Γevaluation x).hom.toAlgebra
  let := (f.residueFieldMap x).hom.toAlgebra
  have : IsScalarTower k (Y.residueField (f x)) (X.residueField x) := IsScalarTower.of_algebraMap_eq' (by
    ext a
    exact (Scheme.Γevaluation_naturality_apply f x (g.appTop ((Scheme.ΓSpecIso (.of k)).inv a))).symm)
  have fin := residueField_finTrdeg k (f ≫ g) x
  have sum := trdeg_add_eq k (Y.residueField (f x)) (A := X.residueField x)
  have small : Algebra.trdeg (Y.residueField (f x)) (X.residueField x) < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_add_self.trans_eq sum) (trdeg_lt_aleph0 k _)
  obtain ⟨a,ha⟩ := Cardinal.lt_aleph0.mp small
  have d : ((natTrdegFiber f x : ℕ∞) : WithBot ℕ∞) ≤ m :=
    (natTrdegFiber_eq_topologicalKrullDim_closure f x).le.trans
      (Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans (dim (f x)))
  rw [natTrdegFiber_eq_toNat_trdeg_residueField,ha,Cardinal.toNat_natCast] at d
  change Algebra.trdeg k (X.residueField x) ≤ Algebra.trdeg k (Y.residueField (f x)) + m
  rw [← sum,ha]
  exact add_le_add le_rfl (by exact_mod_cast d)

variable (Λ : Type) [CommRing Λ]
local notation "U" X => etaleModuleForgetAb.{0,0} Λ X
local notation "H" q => DerivedCategory.Plus.homologyFunctor _ q
local notation "I" f => etaleModuleInverseImage.{0,0} Λ f
local instance kernelUpperSheafify (X : Scheme.{0}) :
    HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) := hasSheafifyEtale X Λ

private theorem stalk_tensor_zero {X : Scheme.{0}} (s : GeometricPoint X) (M L : EtaleModules.{0,0} Λ X)
    (zero : IsZero ((smallEtaleStalkAb s.hom).obj ((U X).obj M))) :
    IsZero ((smallEtaleStalkAb s.hom).obj ((U X).obj (M ⊗ L))) := by
  let Φ := Scheme.pointSmallEtale s.hom
  let T := Φ.sheafFiber (A := ModuleCat.{1} Λ)
  let A := forget₂ (ModuleCat.{1} Λ) AddCommGrpCat.{1}
  let e := Φ.sheafFiberCompIso A
  have z : IsZero (A.obj (T.obj M)) := zero.of_iso (e.app M).symm
  have h : IsZero (T.obj M) := ModuleCat.isZero_iff_subsingleton.mpr (AddCommGrpCat.isZero_iff_subsingleton.mp z)
  have : (tensorRight (T.obj L)).Additive := inferInstance
  have h' := ((tensorRight (T.obj L)).map_isZero h).of_iso (Functor.Monoidal.μIso T M L).symm
  exact (A.map_isZero h').of_iso (e.app (M ⊗ L))

private theorem stalk_pullback_zero {X Y : Scheme.{0}} (f : X ⟶ Y) (s : GeometricPoint X)
    (M : EtaleModules.{0,0} Λ Y) (zero : IsZero ((smallEtaleStalkAb (s.hom ≫ f)).obj ((U Y).obj M))) :
    IsZero ((smallEtaleStalkAb s.hom).obj ((U X).obj ((I f).obj M))) := by
  let A := (smallEtaleStalkAb s.hom).mapIso ((etaleModuleForgetInverseImageIso.{0,0} Λ f).app M).symm
  let cmp := Adjunction.leftAdjointUniq (etaleAbelianInverseImageDirectImageAdj.{0,0} f) (smallEtaleAdjunctionAb f)
  exact zero.of_iso (A ≪≫ (smallEtaleStalkAb s.hom).mapIso (cmp.app ((U Y).obj M)) ≪≫ (smallEtaleStalkPullbackAbIso f s.hom).app ((U Y).obj M))

variable (k : Type) [Field k] [Fintype k] (m : ℕ) [Finite Λ] (ψ : AddChar k Λ)
    (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "π" => fourierVectorBase k m
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "p₁" => pullback.fst (π) (π)
local notation "p₂" => pullback.snd (π) (π)
local notation "L" => fourierVectorKernel k m Λ ψ B o

/-- Pullback along the source projection and twist by the pairing line raises
the upper support bound by at most the relative dimension m. -/
theorem vectorIntegrand_upperSupport (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ (V))) (b : ℤ)
    (upper : etaleUpperSupport k Λ (π) M b) :
    etaleUpperSupport k Λ ((p₂) ≫ (π)) (fourierVectorIntegrand k m Λ ψ B o M) (b+m) := by
  intro i s n hn high
  let sq := (IsPullback.of_hasPullback (π) (π)).flip
  have : LocallyOfFiniteType (π) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : LocallyOfFiniteType (p₁) := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq inferInstance
  have dim : topologicalKrullDim (V) ≤ m := by
    change topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin m) k)) ≤ m
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin]
  have fib := EventualFibreDimension.fiber_dimension_le_of_isPullback _ _ (π) (π) sq m
    (fun y ↦ (((π).fiberι y).isEmbedding.isInducing.topologicalKrullDim_le).trans dim)
  let y := (p₁) (s.hom default)
  let : Algebra k ((V).residueField y) := ((Scheme.ΓSpecIso (.of k)).inv ≫ (π).appTop ≫ (V).Γevaluation y).hom.toAlgebra
  have := residueField_finTrdeg k (π) y
  obtain ⟨t,ht⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k ((V).residueField y))
  change residueTrdeg k (π) y = t at ht
  rw [← pullback.condition] at hn
  have h := hn.trans (residueTrdeg_le_of_fibreDim k (π) (p₁) m fib (s.hom default))
  change (n:Cardinal) ≤ residueTrdeg k (π) y + m at h
  rw [ht] at h
  have num : n ≤ t+m := by exact_mod_cast h
  have a : (n-m:ℕ) ≤ residueTrdeg k (π) y := by rw [ht]; exact_mod_cast (show n-m ≤ t by omega)
  let T := (U _) ⋙ smallEtaleStalkAb s.hom
  let N := (H i).obj M
  have z := upper i (s.map (p₁)) (n-m) a (by omega)
  exact (stalk_tensor_zero Λ s ((I (p₁)).obj N) (L) (stalk_pullback_zero Λ (p₁) s N z)).of_iso
    (T.mapIso (vectorIntegrandHomology k m ψ B o M i)).symm

/-- The ordinary-direct-image version of the normalized vector integral. -/
@[expose] def normalizedVectorStar :
    DerivedCategory.Plus (EtaleModules.{0,0} Λ (V)) ⥤ DerivedCategory.Plus (EtaleModules.{0,0} Λ (V)) :=
  etaleModuleDerivedInverseImagePlus.{0,0} Λ (p₁) ⋙
    etaleModuleDerivedTensorRight Λ (L) (fourierVectorKernel_exact k m Λ ψ B o) ⋙
    etaleModuleDerivedDirectImage.{0,0} Λ (p₂) ⋙ shiftFunctor _ (m:ℤ)

/-- The ordinary-direct-image Fourier integral satisfies the upper perverse
support estimate. It uses the original pairing and normalization. -/
theorem normalizedVectorStar_upperSupport (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ (V)))
    (l b : ℤ) (h : ℕ) (lo : M.IsGE l) (hi : M.IsLE (l+h)) (upper : etaleUpperSupport k Λ (π) M b) :
    etaleUpperSupport k Λ (π) ((normalizedVectorStar Λ k m ψ B o).obj M) b := by
  let K := fourierVectorIntegrand k m Λ ψ B o M
  have ht := (fourierVectorKernel_exact k m Λ ψ B o).1
  have z (q : ℤ) (e : IsZero ((H q).obj M)) : IsZero ((H q).obj K) :=
    ((tensorRight (L)).map_isZero ((I (p₁)).map_isZero e)).of_iso (vectorIntegrandHomology k m ψ B o M q).symm
  have lower : K.IsGE l := (DerivedCategory.Plus.isGE_iff ..).mpr fun q a ↦ z q ((DerivedCategory.Plus.isGE_iff ..).mp lo q a)
  have upperK : K.IsLE (l+h) := (DerivedCategory.Plus.isLE_iff ..).mpr fun q a ↦ z q ((DerivedCategory.Plus.isLE_iff ..).mp hi q a)
  have v := vectorProjection_upperSupport k Λ m K l (b+m) h lower upperK (vectorIntegrand_upperSupport Λ k m ψ B o M b upper)
  intro i s n hn high
  let T := (U _) ⋙ smallEtaleStalkAb s.hom
  have hs := ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ (V)) 0).shiftIso
    (m:ℤ) i ((m:ℤ)+i) rfl).app ((etaleModuleDerivedDirectImage.{0,0} Λ (p₂)).obj K)
  exact (v ((m:ℤ)+i) s n hn (by omega)).of_iso (T.mapIso hs)

end DimensionGrowth.Fourier
