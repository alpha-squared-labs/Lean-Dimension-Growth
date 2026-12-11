/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseTruncationOfCurveParameter
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseExtVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.InverseImageNoPunctualSections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafEffacementCriterion
import StacksFrontier.Homology.DerivedIndexing.Basic

/-! Dévissage for ordinary R¹ on a dense open of affine space.  The
successive local systems may have unrelated ramified curve parameters. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k]
local notation "V" m:arg => Spec (.of (MvPolynomial (Fin m) k))
local notation "I" r:arg f:arg => etaleModuleInverseImage.{0,0} r f
local notation "D" r:arg f:arg => etaleModuleDirectImage.{0,0} r f
local notation "Lisse" r:arg X:arg => Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant r (Scheme.smallEtaleTopology X)

/-- Local systems generated from smooth curve parameters by successive
extensions and lisse subobjects, on a common open of the original base. -/
inductive IsCurveParameterFiltered (Λ : Type) [CommRing Λ] (m : ℕ) (W : (V m).Opens) :
    EtaleModules.{0,0} Λ W.toScheme → Prop
  | parameter {U Cb : Scheme.{0}} (p : Cb ⟶ Spec (.of k)) [IsProper p]
      (j : U ⟶ Cb) [IsOpenImmersion j] [IsCurve k (j ≫ p)] [Smooth (j ≫ p)]
      (φ : (V m) ⟶ Cb) [Smooth φ] (w : W.toScheme ⟶ U) (fac : w ≫ j = W.ι ≫ φ)
      (L : EtaleModules.{0,0} Λ U) (lc : (Lisse Λ U) L) {F : EtaleModules.{0,0} Λ W.toScheme}
      (e : (I Λ w).obj L ≅ F) : IsCurveParameterFiltered Λ m W F
  | extension (A : ShortComplex (EtaleModules.{0,0} Λ W.toScheme)) (seq : A.ShortExact)
      (left : IsCurveParameterFiltered Λ m W A.X₁) (right : IsCurveParameterFiltered Λ m W A.X₃) :
      IsCurveParameterFiltered Λ m W A.X₂
  | subobject {F B : EtaleModules.{0,0} Λ W.toScheme} (i : F ⟶ B) [Mono i]
      (lf : (Lisse Λ W.toScheme) F) (hb : IsCurveParameterFiltered Λ m W B) :
      IsCurveParameterFiltered Λ m W F

variable [IsAlgClosed k] (ℓ a : ℕ) [Fact ℓ.Prime] (hi : IsUnit (ℓ : k))
local notation "R" => ZMod (ℓ^(a+1))

include hi in
/-- On every smaller dense open, the original ordinary first direct image
remains constructible for all the local systems obtained by dévissage. -/
theorem curveParameterFiltered_firstDirectImage (m : ℕ) (W T : (V m).Opens)
    (nt : (T : Set (V m)).Nonempty) (h : T ≤ W) (F : EtaleModules.{0,0} (R) W.toScheme)
    (filt : IsCurveParameterFiltered k (R) m W F) :
    (Lisse (R) W.toScheme) F ∧ IsConstructibleEtaleModule (R)
      (((D (R) T.ι).rightDerived 1).obj ((I (R) ((V m).homOfLE h)).obj F)) := by
  let t := (V m).homOfLE h
  let pull := I (R) t
  let push := D (R) T.ι
  let C := IsConstructibleEtaleModule (X := V m) (R)
  have : C.IsSerreClass := constructibleSerre (R) (V m)
  let lc : ObjectProperty (EtaleModules.{0,0} (R) W.toScheme) := Stacks.ConstantSheaf.IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0,0} W.toScheme.smallEtaleTopology (R)
  have : lc.IsWeakSerreClass := Stacks.ConstantSheaf.isWeakSerreClass_isFiniteTypeLocallyConstantModuleSheaf _ _
  let δ := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives push
  change lc F ∧ C ((push.rightDerived 1).obj (pull.obj F))
  induction filt with
  | parameter p j φ w fac L loc e =>
    have ft : t ≫ W.ι = T.ι := Scheme.homOfLE_ι _ _
    have b : t ≫ w ≫ j = T.ι ≫ φ := by rw [fac,← Category.assoc,ft]
    refine ⟨isLocallyConstantWith_of_iso.{0} (R) _ e
      (isFiniteTypeLocallyConstant_etaleModuleInverseImage_of_hom w (R) L loc),?_⟩
    let ei := (etaleModuleInverseImageCompIso.{0,0} (R) t w).app L ≪≫ pull.mapIso e
    exact C.prop_of_iso ((push.rightDerived 1).mapIso ei)
      (vectorOpen_firstDirectImage_of_curveParameter k p j ℓ a hi m φ T nt (t ≫ w) (by simpa only [Category.assoc] using b) L loc)
  | extension A seq _ _ h₁ h₃ =>
    exact ⟨lc.prop_X₂_of_shortExact seq h₁.1 h₃.1,
      C.prop_X₂_of_exact (δ.exact_map (seq.map_of_exact pull) 1) h₁.2 h₃.2⟩
  | subobject i lf _ ih =>
    refine ⟨lf,?_⟩
    let z := pull.map i
    have : Mono z := inferInstanceAs (Mono (pull.map i))
    let A := ShortComplex.mk z (cokernel.π z) (cokernel.condition z)
    have ex : A.ShortExact := ⟨ShortComplex.exact_cokernel _⟩
    have cok := Stacks.ConstantSheaf.isFiniteTypeLocallyConstantModuleSheaf_cokernel.{0,1,0,0} _ (R) z
      (isFiniteTypeLocallyConstant_etaleModuleInverseImage_of_hom t (R) _ lf)
      (isFiniteTypeLocallyConstant_etaleModuleInverseImage_of_hom t (R) _ ih.1)
    exact C.prop_X₂_of_exact (δ.exact_δ₂ ex 0)
      (C.prop_of_iso (push.rightDerivedZeroIsoSelf.app A.X₃).symm
        (vectorLisse_denseDirectImage_constructible k m (R) T nt _ cok)) ih.2

/-- The higher sheaves and the extension classes of the complex are arbitrary.
The filtration of its bottom sheaf need only exist on one nonempty open. -/
def HasGenericCurveFiltration (Λ : Type) [CommRing Λ] (M : EtaleModules.{0,0} Λ (V 3)) : Prop :=
  ∃ W : (V 3).Opens, (W : Set (V 3)).Nonempty ∧
    IsCurveParameterFiltered k Λ 3 W ((I Λ W.ι).obj M)

omit [IsAlgClosed k] in
theorem HasGenericSmoothCurveParameter.hasGenericCurveFiltration {Λ : Type} [CommRing Λ]
    {M : EtaleModules.{0,0} Λ (V 3)} (h : HasGenericSmoothCurveParameter k Λ M) :
    HasGenericCurveFiltration k Λ M := by
  obtain ⟨U,Cb,p,j,pr,op,cu,sm,φ,sφ,W,ne,w,fac,L,lc,⟨e⟩⟩ := h
  exact ⟨W,ne,.parameter p j φ w fac L lc e⟩

local notation "P" => vectorBoundedConstructible k 3 (R)
local notation "upper" => vectorUpperCondition k 3 (R) 0
local notation "H" idx:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} (R) (V 3)) idx

include hi in
theorem threeSpacePerverseTruncation_of_genericCurveFiltration (K : (P).FullSubcategory)
    (ge : K.obj.IsGE (-2)) (le : K.obj.IsLE 0)
    (filt : HasGenericCurveFiltration k (R) ((H (-2:ℤ)).obj K.obj)) :
    (upper).extensionProduct (upper).rightOrthogonal K := by
  obtain ⟨W,nw,hw⟩ := filt
  obtain ⟨A,na,h₁,h₀⟩ := exists_opens_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule (R)
    (K.property.2 (-1)) (K.property.2 0)
  let T := W ⊓ A
  have nt : (T : Set (V 3)).Nonempty := nonempty_preirreducible_inter W.isOpen A.isOpen nw na
  have wh : T ≤ W := inf_le_left
  let t := (V 3).homOfLE wh
  have ft : t ≫ W.ι = T.ι := Scheme.homOfLE_ι _ _
  have subW : Set.range T.ι.base ⊆ Set.range W.ι.base := by rw [T.range_ι,W.range_ι]; exact wh
  have subA : Set.range T.ι.base ⊆ Set.range A.ι.base := by rw [T.range_ι,A.range_ι]; exact inf_le_right
  let M := (H (-2:ℤ)).obj K.obj
  obtain ⟨bot,first⟩ := curveParameterFiltered_firstDirectImage k ℓ a hi 3 W T nt wh _ hw
  apply threeSpacePerverseTruncation_of_denseFirstDirectImage k _ (by simpa using hi.pow (a+1)) K ge le T nt
  · intro i lo high
    rcases (show i=(-2) ∨ i=(-1) ∨ i=0 by omega) with rfl|rfl|rfl
    · exact isFiniteTypeLocallyConstant_inverseImage_opensι_of_subset (R) _ bot _ subW
    · exact isFiniteTypeLocallyConstant_inverseImage_opensι_of_subset (R) _ h₁ _ subA
    · exact isFiniteTypeLocallyConstant_inverseImage_opensι_of_subset (R) _ h₀ _ subA
  · let e := ((etaleModuleInverseImageCompIso.{0,0} (R) t W.ι).app M).symm ≪≫
      eqToIso (congrArg (fun f ↦ (I (R) f).obj M) ft)
    exact (IsConstructibleEtaleModule (X := V 3) (R)).prop_of_iso (((D (R) T.ι).rightDerived 1).mapIso e) first

include hi in
theorem hasVectorPerverseTruncations_throughThree_iff_remainingCurveFiltrations :
    (∀ m : ℕ, m ≤ 3 → HasVectorPerverseTruncations k m (R)) ↔
      ∀ K : (P).FullSubcategory, K.obj.IsGE (-2) → K.obj.IsLE 0 →
        ¬HasGenericCurveFiltration k (R) ((H (-2:ℤ)).obj K.obj) →
          (upper).extensionProduct (upper).rightOrthogonal K := by
  rw [hasVectorPerverseTruncations_throughThree_iff_remainingCurveParameters k ℓ a hi]
  constructor
  · intro remaining K ge le neg
    exact remaining K ge le fun h ↦ neg (h.hasGenericCurveFiltration k)
  · intro remaining K ge le _
    by_cases h : HasGenericCurveFiltration k (R) ((H (-2:ℤ)).obj K.obj)
    · exact threeSpacePerverseTruncation_of_genericCurveFiltration k ℓ a hi K ge le h
    · exact remaining K ge le h

end DimensionGrowth.Fourier
