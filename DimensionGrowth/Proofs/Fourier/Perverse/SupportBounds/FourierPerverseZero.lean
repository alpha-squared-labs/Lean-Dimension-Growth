/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseTriangles
import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierLineConstructibleHeart
import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! Ordinary truncations preserve bounded constructibility. Comparison with the dimension of
geometric stalks then gives the middle-perverse truncations in dimension zero. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "A" => EtaleModules.{0,0} Λ (V)
local notation "P" => vectorBoundedConstructible k m Λ
local notation "D₀" => (P).FullSubcategory
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (A) i
local notation "T" => DerivedCategory.Plus.TStructure.t (C := (A))

/-- Ordinary truncation of a bounded constructible complex stays bounded constructible. -/
instance vectorBoundedConstructible_hasInducedTStructure : (P).HasInducedTStructure (T) where
  exists_triangle_zero_one K hK := by
    obtain ⟨⟨⟨a,lo⟩,⟨b,hi⟩⟩,co⟩ := hK
    have : K.IsGE a := (DerivedCategory.Plus.isGE_iff ..).mpr lo
    have : K.IsLE b := (DerivedCategory.Plus.isLE_iff ..).mpr hi
    let S := IsConstructibleEtaleModule (X := (V)) Λ
    have : S.IsSerreClass := constructibleSerre Λ (V)
    let L := ((T).truncLT 1).obj K
    let R := ((T).truncGE 1).obj K
    have leL : L.IsLE 0 := (T).isLE_truncLT_obj K 1 0 (by decide)
    have geL : L.IsGE a := inferInstanceAs ((T).IsGE (((T).truncLT 1).obj K) a)
    have geR : R.IsGE 1 := inferInstanceAs ((T).IsGE (((T).truncGE 1).obj K) 1)
    have leR : R.IsLE b := inferInstanceAs ((T).IsLE (((T).truncGE 1).obj K) b)
    refine ⟨L,R,leL,geR,_,_,_,(T).triangleLTGE_distinguished 1 K,(P).le_isoClosure _ ?_,(P).le_isoClosure _ ?_⟩
    · refine ⟨⟨⟨a,(DerivedCategory.Plus.isGE_iff L a).mp geL⟩,
        ⟨0,(DerivedCategory.Plus.isLE_iff L 0).mp leL⟩⟩, fun i ↦ ?_⟩
      by_cases h : i < 1
      · have := DerivedCategory.Plus.isIso_homologyMap_truncLTι_app 1 i h K
        exact S.prop_of_iso (asIso ((H i).map (((T).truncLTι 1).app K))).symm (co i)
      · exact S.prop_of_isZero (DerivedCategory.Plus.isZero_homology_of_isLE L 0 i (by omega))
    · refine ⟨⟨⟨1,(DerivedCategory.Plus.isGE_iff R 1).mp geR⟩,
        ⟨b,(DerivedCategory.Plus.isLE_iff R b).mp leR⟩⟩, fun i ↦ ?_⟩
      by_cases h : 1 ≤ i
      · have := DerivedCategory.Plus.isIso_homologyMap_truncGEπ_app 1 i h K
        exact S.prop_of_iso (asIso ((H i).map (((T).truncGEπ 1).app K))) (co i)
      · exact S.prop_of_isZero (DerivedCategory.Plus.isZero_homology_of_isGE R 1 i (by omega))

/-- A point of affine m-space has residue transcendence degree at most m. -/
theorem vectorResidueTrdeg_le (x : (V)) : residueTrdeg k (fourierVectorBase k m) x ≤ m := by
  have : LocallyOfFiniteType (fourierVectorBase k m) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have dim : topologicalKrullDim (V) ≤ m := by
    change topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin m) k)) ≤ m
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]
  have bound : topologicalKrullDim (closure ({x} : Set (V))) ≤ m :=
    Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans dim
  rw [topologicalKrullDim_closure_singleton_eq_trdeg k (V) (fourierVectorBase k m) x] at bound
  exact Cardinal.toENat_le_natCast.mp (WithBot.coe_le_coe.mp bound)

omit [Finite Λ] in
/-- The geometric upper support bound implies the ordinary upper cohomological bound. -/
theorem vectorUpperCondition_isLE (K : (D₀)) (t : ℤ) (h : vectorUpperCondition k m Λ t K) : K.obj.IsLE t := by
  apply (DerivedCategory.Plus.isLE_iff ..).mpr
  intro i hi
  let F := etaleModuleForgetAb.{0,0} Λ (V)
  have z : IsZero (F.obj ((H i).obj K.obj)) := isZero_of_forall_isZero_smallEtaleStalkAb _ fun s ↦
    h i s 0 (by simp) (by simpa using hi)
  apply (IsZero.iff_id_eq_zero _).mpr
  exact F.map_injective (z.eq_of_src _ _)

omit [Finite Λ] in
/-- An ordinary upper bound implies geometric upper support after allowing m degrees. -/
theorem vectorUpperCondition_of_isLE (K : (D₀)) (t : ℤ) (h : K.obj.IsLE (t-m)) : vectorUpperCondition k m Λ t K := by
  intro i s n hn gt
  have hnm : n ≤ m := by exact_mod_cast hn.trans (vectorResidueTrdeg_le k m _)
  exact (smallEtaleStalkAb s.hom).map_isZero ((etaleModuleForgetAb.{0,0} Λ (V)).map_isZero
    (DerivedCategory.Plus.isZero_homology_of_isLE K.obj (t-m) i (by omega)))

omit [Finite Λ] in
/-- In dimension zero the middle-perverse upper half is exactly the ordinary upper half. -/
theorem vectorUpperCondition_zero_iff (K : (vectorBoundedConstructible k 0 Λ).FullSubcategory) (t : ℤ) :
    vectorUpperCondition k 0 Λ t K ↔ K.obj.IsLE t :=
  ⟨vectorUpperCondition_isLE k 0 Λ K t, fun h ↦ vectorUpperCondition_of_isLE k 0 Λ K t (by simpa using h)⟩

/-- On zero-dimensional affine space over an arbitrary field the ordinary truncation
triangles give genuine perverse truncation triangles inside the finite constructible category. -/
theorem hasVectorPerverseTruncations_zero : HasVectorPerverseTruncations k 0 Λ := by
  let Q := vectorBoundedConstructible k 0 Λ
  let t := DerivedCategory.Plus.TStructure.t
    (C := EtaleModules.{0,0} Λ (Spec (.of (MvPolynomial (Fin 0) k))))
  apply hasVectorPerverseTruncations_of_tStructure k 0 Λ (Q.tStructure t)
  intro n
  funext X
  exact propext (((Q.tStructure t).le_iff_isLE X n).trans
    ((Q.tStructure_isLE_iff t X n).trans (vectorUpperCondition_zero_iff k Λ X n).symm))

end DimensionGrowth.Fourier
