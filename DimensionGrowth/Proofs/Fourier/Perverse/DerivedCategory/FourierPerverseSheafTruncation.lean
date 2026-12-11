/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.SupportBounds.FourierPerverseSupportTorsion
import StacksFrontier.Algebra.Homology.DerivedCategory.HomEqualDegree
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowTruncation
import StacksFrontier.Homology.DerivedIndexing.Basic
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! The degree-zero truncation triangle in all affine dimensions. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable (k : Type) [Field k] (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "A" => EtaleModules.{0,0} Λ (V)
local notation "P" => vectorBoundedConstructible k m Λ
local notation "U" => vectorUpperCondition k m Λ 0
local notation "S₀" => DerivedCategory.Plus.singleFunctor (A) 0
local notation "H" t:arg => DerivedCategory.Plus.homologyFunctor (A) t

private def vectorSheafSingle (M : A) (hc : IsConstructibleEtaleModule Λ M) : (P).FullSubcategory := by
  let C := IsConstructibleEtaleModule (X := (V)) Λ
  have : C.IsSerreClass := constructibleSerre Λ (V)
  let Y := (S₀).obj M
  have ge : Y.IsGE 0 := inferInstanceAs (((S₀).obj M).IsGE 0)
  have le : Y.IsLE 0 := inferInstanceAs (((S₀).obj M).IsLE 0)
  refine ⟨Y,⟨⟨⟨0,(DerivedCategory.Plus.isGE_iff Y 0).mp ge⟩,⟨0,(DerivedCategory.Plus.isLE_iff Y 0).mp le⟩⟩,fun i ↦ ?_⟩⟩
  rcases lt_trichotomy i 0 with h|rfl|h
  · exact C.prop_of_isZero (DerivedCategory.Plus.isZero_homology_of_isGE Y 0 i h)
  · exact C.prop_of_iso ((DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := (A)) 0).app M).symm hc
  · exact C.prop_of_isZero (DerivedCategory.Plus.isZero_homology_of_isLE Y 0 i h)

local notation "W" => {s : GeometricPoint (V) | 1 ≤ residueTrdeg k (fourierVectorBase k m) (s.hom default)}

private theorem vectorSheafSingle_upper (M : A) (hc : IsConstructibleEtaleModule Λ M)
    (pt : stalksZeroOn Λ (W) M) : (U) (vectorSheafSingle k m Λ M hc) := by
  intro i s n hn gt
  let G := etaleModuleForgetAb.{0,0} Λ (V) ⋙ smallEtaleStalkAb s.hom
  let Y := (S₀).obj M
  rcases lt_trichotomy i 0 with hi|rfl|hi
  · exact G.map_isZero (DerivedCategory.Plus.isZero_homology_of_isGE Y 0 i hi)
  · have pos : 1 ≤ n := by omega
    have cpos : (1 : Cardinal) ≤ (n : Cardinal) := by exact_mod_cast pos
    have hs : s ∈ (W) := cpos.trans hn
    exact (pt s hs).of_iso (G.mapIso ((DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := (A)) 0).app M))
  · exact G.map_isZero (DerivedCategory.Plus.isZero_homology_of_isLE Y 0 i hi)

private theorem vectorSheafSingle_rightOrthogonal (Q : A) (cQ : IsConstructibleEtaleModule Λ Q)
    (free : ∀ (T : A), stalksZeroOn Λ (W) T →
      ∀ f : T ⟶ Q, f = 0) : (U).rightOrthogonal (vectorSheafSingle k m Λ Q cQ) := by
  intro X f hX
  have le := vectorUpperCondition_isLE k m Λ X 0 hX
  have pX : stalksZeroOn Λ (W) ((H 0).obj X.obj) := fun s hs ↦ hX 0 s 1 (by simpa using hs) (by decide)
  have : ((P).ι.obj X).IsLE 0 := le
  have : ((P).ι.obj (vectorSheafSingle k m Λ Q cQ)).IsGE 0 := inferInstanceAs (((S₀).obj Q).IsGE 0)
  apply (P).ι.map_injective
  rw [Functor.map_zero]
  apply DerivedCategory.Plus.ι.map_injective
  rw [Functor.map_zero]
  apply DerivedCategory.eq_zero_of_isLE_of_isGE_of_homologyFunctor_map_eq_zero 0
  change (H 0).map ((P).ι.map f) = 0
  let e := (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := (A)) 0).app Q
  apply (cancel_mono e.hom).mp
  rw [zero_comp]
  exact free _ pX _

/-- On affine space of arbitrary dimension, all complexes concentrated
in ordinary degree zero admit a middle-perverse truncation triangle. -/
theorem vectorPerverseTruncation_degreeZero (K : (P).FullSubcategory)
    (ge : K.obj.IsGE 0) (le : K.obj.IsLE 0) : (U).extensionProduct (U).rightOrthogonal K := by
  obtain ⟨F,⟨e⟩⟩ := DerivedCategory.Plus.exists_iso_singleFunctor_obj_of_isGE_of_isLE K.obj 0
  let C := IsConstructibleEtaleModule (X := (V)) Λ
  have : C.IsSerreClass := constructibleSerre Λ (V)
  let e₀ := (H 0).mapIso e ≪≫ (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := (A)) 0).app F
  have cF : C F := C.prop_of_iso e₀ (K.property.2 0)
  obtain ⟨S,eq,ex,cT,cQ,pT,free⟩ := constructibleStalkSupportDecomposition Λ (W) F cF
  subst F
  let L := vectorSheafSingle k m Λ S.X₁ cT
  let M := vectorSheafSingle k m Λ S.X₂ cF
  let R := vectorSheafSingle k m Λ S.X₃ cQ
  have a := vectorSheafSingle_upper k m Λ S.X₁ cT pT
  have b := vectorSheafSingle_rightOrthogonal k m Λ S.X₃ cQ free
  let m₁ : L ⟶ M := ObjectProperty.homMk ((S₀).map S.f)
  let m₂ : M ⟶ R := ObjectProperty.homMk ((S₀).map S.g)
  let m₃ : R ⟶ L⟦(1:ℤ)⟧ := (P).fullyFaithfulι.preimage
    (Stacks.DerivedIndexing.singleδPlus ex ≫ ((P).ι.commShiftIso (1:ℤ)).inv.app L)
  have dist : Triangle.mk m₁ m₂ m₃ ∈ distTriang (P).FullSubcategory := by
    change (P).ι.mapTriangle.obj _ ∈ distTriang _
    refine isomorphic_distinguished _ (Stacks.DerivedIndexing.singleTrianglePlus_distinguished ex) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [m₁]) (by simp [m₂]) ?_)
    simp [m₃]
    exact Category.comp_id _
  have window : (U).extensionProduct (U).rightOrthogonal M := ⟨L,R,m₁,m₂,m₃,dist,a,b⟩
  exact ((U).extensionProduct (U).rightOrthogonal).prop_of_iso
    ((P).isoMk (X := M) (Y := K) e.symm) window
end DimensionGrowth.Fourier
