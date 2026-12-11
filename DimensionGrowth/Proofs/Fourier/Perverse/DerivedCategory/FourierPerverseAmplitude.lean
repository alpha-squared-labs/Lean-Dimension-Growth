/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.SupportBounds.FourierPerverseZero
import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-! The open truncation problem only concerns the ordinary cohomological interval
from 1-m to 0. The two outside ranges are absorbed by the upper and lower halves. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated Stacks.ArtinSchreier Stacks.EtaleCohomology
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
local notation "U" => vectorUpperCondition k m Λ 0

/-- The stalkwise cohomological vanishing inequalities are preserved by extensions. -/
instance vectorUpperCondition_extensionClosed (t : ℤ) :
    (vectorUpperCondition k m Λ t).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ i s n hn high ↦ by
    let H := DerivedCategory.Plus.homologyFunctor (A) i
    let S := etaleModuleForgetAb.{0,0} Λ (V)
    let F := smallEtaleStalkAb s.hom
    have ex := H.map_distinguished_exact _ ((P).ι.map_distinguished T hT)
    exact ((ex.map S).map F).isZero_X₂ ((h₁ i s n hn high).eq_of_src _ _)
      ((h₃ i s n hn high).eq_of_tgt _ _)

/-- It suffices to construct the truncation triangle for complexes whose ordinary
cohomology occurs in the m degrees 1-m through 0. In particular on a curve
the remaining problem only concerns single constructible sheaves in degree zero. -/
theorem hasVectorPerverseTruncations_of_window
    (window : ∀ K : (D₀), K.obj.IsGE (1-(m:ℤ)) → K.obj.IsLE 0 →
      (U).extensionProduct (U).rightOrthogonal K) : HasVectorPerverseTruncations k m Λ := by
  let t := (P).tStructure (DerivedCategory.Plus.TStructure.t (C := (A)))
  let n : ℤ := 1 - m
  let O := (U).rightOrthogonal
  intro K
  let L := (t.truncLT n).obj K
  let R := (t.truncGE n).obj K
  let M := (t.truncLT 1).obj R
  let A' := (t.truncGE 1).obj R
  have leL : t.IsLE L (0-m) := t.isLE_truncLT_obj _ _ _ (by dsimp [n]; omega)
  have hL : (U) L := vectorUpperCondition_of_isLE k m Λ L 0 (((P).tStructure_isLE_iff _ _ _).mp leL)
  have geR : t.IsGE R n := inferInstanceAs (t.IsGE ((t.truncGE n).obj K) n)
  have geM : t.IsGE M n := inferInstanceAs (t.IsGE ((t.truncLT 1).obj R) n)
  have leM : t.IsLE M 0 := t.isLE_truncLT_obj _ _ _ (by decide)
  have hM := window M (((P).tStructure_isGE_iff _ _ _).mp geM) (((P).tStructure_isLE_iff _ _ _).mp leM)
  have hA : O A' := by
    intro X f hX
    have : t.IsLE X 0 := ((P).tStructure_isLE_iff _ _ _).mpr (vectorUpperCondition_isLE k m Λ X 0 hX)
    have : t.IsGE A' 1 := inferInstanceAs (t.IsGE ((t.truncGE 1).obj R) 1)
    exact t.zero f 0 1 (by decide)
  have hR : ((U).extensionProduct O).extensionProduct O R :=
    ⟨M,A',_,_,_,t.triangleLTGE_distinguished 1 R,hM,hA⟩
  rw [ObjectProperty.extensionProduct_assoc] at hR
  have ho : O.extensionProduct O ≤ O := ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ le_rfl le_rfl
  have hK : (U).extensionProduct ((U).extensionProduct O) K :=
    ⟨L,R,_,_,_,t.triangleLTGE_distinguished n K,hL,ObjectProperty.monotone_extensionProduct_right (U) ho _ hR⟩
  rw [← ObjectProperty.extensionProduct_assoc] at hK
  have hu : (U).extensionProduct (U) ≤ (U) := ObjectProperty.extensionProduct_le_of_isTriangulatedClosed₂ le_rfl le_rfl
  obtain ⟨X,Y,f,g,h,dist,hX,hY⟩ := ObjectProperty.monotone_extensionProduct_left O hu _ hK
  exact ⟨X,Y,hX,hY,f,g,h,dist⟩

end DimensionGrowth.Fourier
