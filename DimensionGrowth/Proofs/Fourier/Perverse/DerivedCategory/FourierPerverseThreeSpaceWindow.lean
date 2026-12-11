/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseTwoDegree
public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerversePointComparison
import StacksFrontier.Topology.Sober.Generization
import StacksFrontier.Topology.Spectral.BijectionHomeomorph
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.SpecializationTrdeg
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowTruncation
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! Perverse truncation when the middle support inequalities hold in ordinary degrees below −1. -/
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
local notation "A₀" => EtaleModules.{0,0} Λ (V)
local notation "P" => vectorBoundedConstructible k m Λ
local notation "U" => vectorUpperCondition k m Λ 0
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (A₀) i
local notation "G" s:arg => etaleModuleForgetAb.{0,0} Λ (V) ⋙ smallEtaleStalkAb (GeometricPoint.hom s)



/-- The support inequalities in degrees strictly below −1 suffice for an
arbitrary bounded constructible complex. The strata, monodromy, and
extension data in degrees −1 and 0 are unrestricted. -/
theorem vectorPerverseTruncation_of_deepSupport (K : (P).FullSubcategory)
    (deep : ∀ (i : ℤ), i < -1 → ∀ (s : GeometricPoint (V)) (n : ℕ),
      n ≤ residueTrdeg k (fourierVectorBase k m) (s.hom default) → 0 < i+n →
      IsZero ((G s).obj ((H i).obj K.obj))) :
    (U).extensionProduct (U).rightOrthogonal K := by
  let t := (P).tStructure (DerivedCategory.Plus.TStructure.t (C := (A₀)))
  let O := (U).rightOrthogonal
  let L := (t.truncLT (-1)).obj K
  let R := (t.truncGE (-1)).obj K
  let M := (t.truncLT 1).obj R
  let A' := (t.truncGE 1).obj R
  let E := (P).ι.mapTriangle.obj ((t.triangleLTGE (-1)).obj K)
  have dist := (P).ι.map_distinguished _ (t.triangleLTGE_distinguished (-1) K)
  have geR : t.IsGE R (-1) := inferInstanceAs (t.IsGE ((t.truncGE (-1)).obj K) (-1))
  have leL : t.IsLE L (-2) := t.isLE_truncLT_obj K (-1) (-2) (by decide)
  have hL : (U) L := by
    intro i s n hn gt
    by_cases hi : i < -1
    · have iso := DerivedCategory.Plus.isIso_homologyMap_mor₁_of_isGE₃ E dist i (-1)
        (((P).tStructure_isGE_iff _ _ _).mp geR) hi
      exact (deep i hi s n hn gt).of_iso ((G s).mapIso (asIso ((H i).map E.mor₁)))
    · have : L.obj.IsLE (-2) := ((P).tStructure_isLE_iff _ _ _).mp leL
      exact (G s).map_isZero (DerivedCategory.Plus.isZero_homology_of_isLE L.obj (-2) i (by omega))
  have geM : t.IsGE M (-1) := inferInstanceAs (t.IsGE ((t.truncLT 1).obj R) (-1))
  have leM : t.IsLE M 0 := t.isLE_truncLT_obj _ _ _ (by decide)
  have good := vectorPerverseTruncation_twoDegrees k m Λ M
    (((P).tStructure_isGE_iff _ _ _).mp geM) (((P).tStructure_isLE_iff _ _ _).mp leM)
  have hA : O A' := by
    intro X f hX
    have : t.IsLE X 0 := ((P).tStructure_isLE_iff _ _ _).mpr (vectorUpperCondition_isLE k m Λ X 0 hX)
    have : t.IsGE A' 1 := inferInstanceAs (t.IsGE ((t.truncGE 1).obj R) 1)
    exact t.zero f 0 1 (by decide)
  have hR : ((U).extensionProduct O).extensionProduct O R :=
    ⟨M,A',_,_,_,t.triangleLTGE_distinguished 1 R,good,hA⟩
  rw [ObjectProperty.extensionProduct_assoc] at hR
  have ho : O.extensionProduct O ≤ O := ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ le_rfl le_rfl
  have hK : (U).extensionProduct ((U).extensionProduct O) K :=
    ⟨L,R,_,_,_,t.triangleLTGE_distinguished (-1) K,hL,ObjectProperty.monotone_extensionProduct_right (U) ho _ hR⟩
  rw [← ObjectProperty.extensionProduct_assoc] at hK
  exact ObjectProperty.monotone_extensionProduct_left O
    (ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ le_rfl le_rfl) K hK

/-- On affine three-space, vanishing of H⁻² at its geometric generic
point gives an actual perverse truncation triangle, with all other
cohomology sheaves and all boundary monodromy unrestricted. -/
theorem threeSpacePerverseTruncation_of_genericMinusTwo
    (K : (vectorBoundedConstructible k 3 Λ).FullSubcategory)
    (van : ∀ s : GeometricPoint (Spec (.of (MvPolynomial (Fin 3) k))),
      s.hom default = genericPoint _ → IsZero (((etaleModuleForgetAb.{0,0} Λ _ ⋙ smallEtaleStalkAb s.hom)).obj
        ((DerivedCategory.Plus.homologyFunctor _ (-2)).obj K.obj))) :
    (vectorUpperCondition k 3 Λ 0).extensionProduct (vectorUpperCondition k 3 Λ 0).rightOrthogonal K := by
  apply vectorPerverseTruncation_of_deepSupport
  intro i hi s n hn gt
  have b : n ≤ 3 := by exact_mod_cast hn.trans (vectorResidueTrdeg_le k 3 _)
  obtain rfl : i = -2 := by omega
  obtain rfl : n = 3 := by omega
  exact van s ((vector_fullResidueTrdeg_iff k 3 _).mp hn)

end DimensionGrowth.Fourier
