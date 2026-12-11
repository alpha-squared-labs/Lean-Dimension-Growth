/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseSheafTruncation
public import DimensionGrowth.Proofs.Fourier.Perverse.CurvesAndSurfaces.FourierPerverseLineSupport
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowTruncation
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.SpecializationTrdeg
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! In dimension two the only negative degree in the perverse truncation
window is −1. Its support condition is the vanishing of its geometric generic stalk. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "V" d:arg => Spec (.of (MvPolynomial (Fin d) k))
local notation "A₀" d:arg => EtaleModules.{0,0} Λ (V d)
local notation "P" d:arg => vectorBoundedConstructible k d Λ
local notation "U" d:arg => vectorUpperCondition k d Λ 0
local notation "H" d:arg "," i:arg => DerivedCategory.Plus.homologyFunctor (A₀ d) i
local notation "S" d:arg "," s:arg => etaleModuleForgetAb.{0,0} Λ (V d) ⋙ smallEtaleStalkAb (GeometricPoint.hom s)

/-- On affine space the unique point of full residue transcendence degree
is the generic point. -/
theorem vector_fullResidueTrdeg_iff (x : (V m)) :
    (m : Cardinal) ≤ residueTrdeg k (fourierVectorBase k m) x ↔ x = genericPoint (V m) := by
  let π := fourierVectorBase k m
  have : LocallyOfFiniteType π := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  constructor
  · intro h
    by_contra ne
    have lt := trdeg_residueField_lt_of_specialization k (V m) π (genericPoint_specializes x) (Ne.symm ne)
    exact (not_lt_of_ge h) (lt.trans_le (vectorResidueTrdeg_le k m _))
  · rintro rfl
    have eq := topologicalKrullDim_eq_trdeg_residueField k (V m) π _ (genericPoint_spec (V m))
    change topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin m) k)) =
      ↑(Cardinal.toENat (residueTrdeg k π (genericPoint (V m)))) at eq
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field,
      zero_add,Nat.card_fin] at eq
    apply Cardinal.natCast_le_toENat.mp
    exact WithBot.coe_le_coe.mp eq.le

/-- If the negative ordinary cohomology already satisfies the upper support
bounds, cutting the top sheaf gives the perverse truncation of the complex.
The extension class between the ordinary degrees is arbitrary. -/
theorem vectorPerverseTruncation_of_lowerSupport (K : (P m).FullSubcategory) (le : K.obj.IsLE 0)
    (neg : ∀ (i : ℤ), i < 0 → ∀ (s : GeometricPoint (V m)) (n : ℕ),
      n ≤ residueTrdeg k (fourierVectorBase k m) (s.hom default) → 0 < i+n →
      IsZero ((S m,s).obj ((H m,i).obj K.obj))) :
    (U m).extensionProduct (U m).rightOrthogonal K := by
  let t := (P m).tStructure (DerivedCategory.Plus.TStructure.t (C := (A₀ m)))
  let D := (t.triangleLTGE 0).obj K
  have dist := t.triangleLTGE_distinguished 0 K
  let L := (t.truncLT 0).obj K
  let R := (t.truncGE 0).obj K
  have : t.IsLE K 0 := ((P m).tStructure_isLE_iff _ _ _).mpr le
  have geR : R.obj.IsGE 0 := ((P m).tStructure_isGE_iff _ _ _).mp (inferInstanceAs (t.IsGE ((t.truncGE 0).obj K) 0))
  have leR : R.obj.IsLE 0 := ((P m).tStructure_isLE_iff _ _ _).mp (inferInstanceAs (t.IsLE ((t.truncGE 0).obj K) 0))
  have lR := vectorPerverseTruncation_degreeZero k m Λ R geR leR
  have lL : (U m) L := by
    intro i s n hn gt
    by_cases hi : i < 0
    · let E := (P m).ι.mapTriangle.obj D
      have dist' := (P m).ι.map_distinguished D dist
      have := DerivedCategory.Plus.isIso_homologyMap_mor₁_of_isGE₃ E dist' i 0 geR hi
      exact (neg i hi s n hn gt).of_iso ((S m,s).mapIso (asIso ((H m,i).map E.mor₁)))
    · have leL : L.obj.IsLE (-1) := ((P m).tStructure_isLE_iff _ _ _).mp
          (t.isLE_truncLT_obj K 0 (-1) (by decide))
      exact (S m,s).map_isZero (DerivedCategory.Plus.isZero_homology_of_isLE L.obj (-1) i (by omega))
  have glued : (U m).extensionProduct ((U m).extensionProduct (U m).rightOrthogonal) K :=
    ⟨L,R,_,_,_,dist,lL,lR⟩
  rw [← ObjectProperty.extensionProduct_assoc] at glued
  have sub : (U m).extensionProduct (U m) ≤ (U m) :=
    ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ le_rfl le_rfl
  exact ObjectProperty.monotone_extensionProduct_left _ sub K glued

/-- On the affine plane, vanishing of the geometric generic stalk of H⁻¹
suffices for the whole truncation, independently of H⁰ and of extension data. -/
theorem planePerverseTruncation_of_genericVanishing (K : (P 2).FullSubcategory) (le : K.obj.IsLE 0)
    (generic : ∀ s : GeometricPoint (V 2), s.hom default = genericPoint (V 2) →
      IsZero ((S 2,s).obj ((H 2,(-1:ℤ)).obj K.obj))) :
    (U 2).extensionProduct (U 2).rightOrthogonal K := by
  apply vectorPerverseTruncation_of_lowerSupport k 2 Λ K le
  intro i hi s n hn gt
  have b : n ≤ 2 := by exact_mod_cast hn.trans (vectorResidueTrdeg_le k 2 _)
  obtain rfl : i = -1 := by omega
  obtain rfl : n = 2 := by omega
  exact generic s ((vector_fullResidueTrdeg_iff k 2 _).mp hn)

end DimensionGrowth.Fourier
