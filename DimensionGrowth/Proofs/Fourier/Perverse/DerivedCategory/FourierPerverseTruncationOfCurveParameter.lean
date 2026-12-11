/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseCurveParameterTruncation
public import DimensionGrowth.Proofs.Fourier.Perverse.CurvesAndSurfaces.FourierPerversePlane
public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseLineTruncation
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseExtVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.InverseImageNoPunctualSections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel

/-! Removing bottom sheaves with a generic smooth curve parameter from the
ordinary-window test for perverse truncations on geometric three-space. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [IsAlgClosed k]
local notation "V" => Spec (.of (MvPolynomial (Fin 3) k))
local notation "I" r:arg f:arg => etaleModuleInverseImage.{0,0} r f

/-- Generic pullback from a smooth curve parameter. Only the given sheaf
is constrained, on some nonempty open of the original affine three-space. -/
@[expose] def HasGenericSmoothCurveParameter (Λ : Type) [CommRing Λ] (M : EtaleModules.{0,0} Λ (V)) : Prop :=
  ∃ (U Cb : Scheme.{0}) (p : Cb ⟶ Spec (.of k)) (j : U ⟶ Cb),
    IsProper p ∧ IsOpenImmersion j ∧ IsCurve k (j ≫ p) ∧ Smooth (j ≫ p) ∧
    ∃ φ : (V) ⟶ Cb, Smooth φ ∧ ∃ W : (V).Opens, (W : Set (V)).Nonempty ∧
      ∃ (w : W.toScheme ⟶ U), w ≫ j = W.ι ≫ φ ∧
        ∃ L : EtaleModules.{0,0} Λ U,
          Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ U.smallEtaleTopology L ∧
            Nonempty ((I Λ w).obj L ≅ (I Λ W.ι).obj M)

variable (ℓ a : ℕ) [Fact ℓ.Prime] (hi : IsUnit (ℓ : k))
local notation "R" => ZMod (ℓ^(a+1))
local notation "P" => vectorBoundedConstructible k 3 (R)
local notation "upper" => vectorUpperCondition k 3 (R) 0
local notation "H" idx:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} (R) (V)) idx

include hi in
/-- In the three-degree window an arbitrary parameter open for H⁻² suffices.
Constructibility supplies a common finer lisse open for the two higher sheaves. -/
theorem threeSpacePerverseTruncation_of_genericCurveParameter (K : (P).FullSubcategory)
    (ge : K.obj.IsGE (-2)) (le : K.obj.IsLE 0)
    (param : HasGenericSmoothCurveParameter k (R) ((H (-2:ℤ)).obj K.obj)) :
    (upper).extensionProduct (upper).rightOrthogonal K := by
  obtain ⟨U,Cb,p,j,pr,op,cu,sm,φ,smφ,W,ne,w,fac,L,loc,⟨e⟩⟩ := param
  obtain ⟨A,na,h₁,h₀⟩ := exists_opens_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule (R)
    (K.property.2 (-1)) (K.property.2 0)
  let T := W ⊓ A
  have nt : (T : Set (V)).Nonempty := nonempty_preirreducible_inter W.isOpen A.isOpen ne na
  have tW : T ≤ W := inf_le_left
  let t := (V).homOfLE tW
  have ft : t ≫ W.ι = T.ι := Scheme.homOfLE_ι _ _
  have subW : Set.range T.ι.base ⊆ Set.range W.ι.base := by rw [T.range_ι,W.range_ι]; exact tW
  have subA : Set.range T.ι.base ⊆ Set.range A.ι.base := by rw [T.range_ι,A.range_ι]; exact inf_le_right
  have bot := isLocallyConstantWith_of_iso.{0} (R) _ e
    (isFiniteTypeLocallyConstant_etaleModuleInverseImage_of_hom w (R) L loc)
  apply threeSpacePerverseTruncation_of_curveParameter k p j ℓ a hi K ge le φ T nt (t ≫ w)
    (by rw [Category.assoc, fac, ← Category.assoc, ft])
  · intro i lo high
    rcases (show i=(-2) ∨ i=(-1) ∨ i=0 by omega) with rfl|rfl|rfl
    · exact isFiniteTypeLocallyConstant_inverseImage_opensι_of_subset (R) _ bot _ subW
    · exact isFiniteTypeLocallyConstant_inverseImage_opensι_of_subset (R) _ h₁ _ subA
    · exact isFiniteTypeLocallyConstant_inverseImage_opensι_of_subset (R) _ h₀ _ subA
  · exact loc
  · exact (etaleModuleInverseImageCompIso.{0,0} (R) t w).app L ≪≫ (I (R) t).mapIso e ≪≫
      ((etaleModuleInverseImageCompIso.{0,0} (R) t W.ι).app _).symm ≪≫
        eqToIso (congrArg (fun f ↦ (I (R) f).obj ((H (-2:ℤ)).obj K.obj)) ft)

include hi in
/-- For dimensions at most three, existence of all the geometric truncation
triangles is equivalent to testing only the three-dimensional ordinary window
whose bottom sheaf has no generic smooth curve parameter. -/
theorem hasVectorPerverseTruncations_throughThree_iff_remainingCurveParameters :
    (∀ m : ℕ, m ≤ 3 → HasVectorPerverseTruncations k m (R)) ↔
      ∀ K : (P).FullSubcategory, K.obj.IsGE (-2) → K.obj.IsLE 0 →
        ¬HasGenericSmoothCurveParameter k (R) ((H (-2:ℤ)).obj K.obj) →
          (upper).extensionProduct (upper).rightOrthogonal K := by
  constructor
  · intro all K _ _ _
    obtain ⟨A,B,hA,hB,f,g,h,dist⟩ := all 3 le_rfl K
    exact ⟨A,B,f,g,h,dist,hA,hB⟩
  · intro remaining m bound
    interval_cases m
    · exact hasVectorPerverseTruncations_zero k (R)
    · exact hasVectorPerverseTruncations_line k (R)
    · exact hasVectorPerverseTruncations_plane k (R)
    · apply hasVectorPerverseTruncations_of_window
      intro K ge le
      by_cases param : HasGenericSmoothCurveParameter k (R) ((H (-2:ℤ)).obj K.obj)
      · exact threeSpacePerverseTruncation_of_genericCurveParameter k ℓ a hi K ge le param
      · exact remaining K ge le param

end DimensionGrowth.Fourier
