/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseStratifiedBoundary
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.HigherDirectImageTorsionDevissage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafEffacementCriterion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel
import StacksFrontier.Homology.DerivedIndexing.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.InverseImageNoPunctualSections
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LowerShriekAffineLine.ConstructibleDescent
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.FiniteDirectImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule

/-! Three-dimensional truncation for a generic bottom sheaf with a
trivializing cover admitting a smooth proper model. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (k : Type) [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime] (hi : IsUnit (ℓ : k)) (a : ℕ)
local notation "R" => ZMod (ℓ^(a+1))
local notation "V" => Spec (.of (MvPolynomial (Fin 3) k))
local notation "P" => vectorBoundedConstructible k 3 (R)
local notation "U" => vectorUpperCondition k 3 (R) 0
local notation "H" idx:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} (R) (V)) idx
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (R) f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} (R) f

include hi in
/-- One smooth proper model of a single finite surjective cover trivializing
the generic H⁻² yields the actual truncation of the three-degree
complex. Shrinking the open by generic constructibility permits arbitrary
ramification, inseparability and residue-characteristic divisibility of the degree. -/
theorem threeSpacePerverseTruncation_of_smoothTrivializingModel (K : (P).FullSubcategory)
    (ge : K.obj.IsGE (-2)) (le : K.obj.IsLE 0) (W : (V).Opens) (ne : (W : Set (V)).Nonempty)
    (ls : ∀ idx : ℤ, -2 ≤ idx → idx ≤ 0 → Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (R)
      W.toScheme.smallEtaleTopology ((I W.ι).obj ((H idx).obj K.obj)))
    {S X : Scheme.{0}} [Nonempty S] [IsIntegral X] (v : S ⟶ W.toScheme) [IsFinite v] [Surjective v]
    (s : S ⟶ X) [IsOpenImmersion s] (π : X ⟶ (V)) [IsProper π] (fac : v ≫ W.ι = s ≫ π)
    (p : X ⟶ Spec (.of k)) (n : ℕ) [SmoothOfRelativeDimension n p]
    (M : ModuleCat.{1} (R)) (fg : Module.Finite (R) M)
    (triv : (I v).obj ((I W.ι).obj ((H (-2:ℤ)).obj K.obj)) ≅
      (constantSheaf S.smallEtaleTopology (ModuleCat.{1} (R))).obj M) :
    (U).extensionProduct (U).rightOrthogonal K := by
  let L := (I W.ι).obj ((H (-2:ℤ)).obj K.obj)
  let C := (constantSheaf S.smallEtaleTopology (ModuleCat.{1} (R))).obj M
  let B := (D v).obj C
  have : Nonempty W.toScheme := ne.to_subtype
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  have : IsLocallyNoetherian W.toScheme := LocallyOfFiniteType.isLocallyNoetherian W.ι
  have : CompactSpace W.toScheme := isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have : IsNoetherian W.toScheme := ⟨⟩
  have cb : IsConstructibleEtaleModule (R) B := by
    let site := BigEtaleSite.ofSet ({S,W.toScheme} : Set Scheme.{0})
    have hs : site.Contains S := BigEtaleSite.contains_ofSet _ (by simp)
    have hw : site.Contains W.toScheme := BigEtaleSite.contains_ofSet _ (by simp)
    let f : site.obj S hs ⟶ site.obj W.toScheme hw := ObjectProperty.homMk v
    have : IsFinite (site.inclusion.map f) := inferInstanceAs (IsFinite v)
    have : LocallyOfFinitePresentation (site.inclusion.map f) := inferInstanceAs (LocallyOfFinitePresentation v)
    have : CompactSpace (site.obj S hs).obj := QuasiCompact.compactSpace_of_compactSpace v
    have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian v
    have : QuasiSeparatedSpace (site.obj S hs).obj := inferInstanceAs (QuasiSeparatedSpace S)
    exact (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf (R) site hw _).mpr
      (isConstructibleEtaleModule_directImage_of_isFinite site (R) f
        (isConstructibleEtaleModule_constantSheaf_of_finite site (site.obj S hs) (R) M fg))
  obtain ⟨O,no,lc,_⟩ := exists_opens_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule (R) cb cb
  let T := W.ι ''ᵁ O
  let t := (V).homOfLE (W.ι_image_le O)
  have ft : t ≫ W.ι = T.ι := Scheme.homOfLE_ι _ _
  have sub : Set.range T.ι.base ⊆ Set.range W.ι.base := by rw [T.range_ι,W.range_ι]; exact W.ι_image_le O
  have nt : (T : Set (V)).Nonempty := no.image _
  let b := pullback.fst v t
  let v' := pullback.snd v t
  let C' := (constantSheaf (pullback v t).smallEtaleTopology (ModuleCat.{1} (R))).obj M
  have : Nonempty T.toScheme := nt.to_subtype
  have : Surjective v' := inferInstanceAs (Surjective (pullback.snd v t))
  have : Nonempty ((pullback v t : Scheme.{0}).carrier) := ⟨Classical.choose (v'.surjective (Classical.choice (inferInstance : Nonempty T.toScheme)))⟩
  have : IsFinite v' := inferInstanceAs (IsFinite (pullback.snd v t))
  have : IsOpenImmersion b := inferInstanceAs (IsOpenImmersion (pullback.fst v t))
  let e : (I t).obj B ≅ (D v').obj C' :=
    etaleModuleInverseImageDirectImageIsoOfIsFinite (R) v t b v' (IsPullback.of_hasPullback _ _) C ≪≫
      (D v').mapIso ((etaleModuleInverseImageConstantIso.{0,0} (R) b).app M)
  have locB : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (R) T.toScheme.smallEtaleTopology ((I t).obj B) :=
    by
      let e₀ := (etaleModuleInverseImageCompIso.{0,0} (R) (W.ι.isoImage O).inv O.ι).app B
      have hloc := isLocallyConstantWith_inverseImage (R) (ModuleCat.isFG (R)) (W.ι.isoImage O).inv lc
      simpa only [Scheme.Opens.isoImage_ι_inv_ι] using (isLocallyConstantWith_of_iso.{0} (R) _ e₀.symm hloc)
  let locK := fun idx lo hi ↦ isFiniteTypeLocallyConstant_inverseImage_opensι_of_subset (R) _ (ls idx lo hi) T sub
  apply threeSpacePerverseTruncation_of_denseFirstDirectImage k _ (by simpa using hi.pow (a+1)) K ge le T nt locK
  let Q := IsConstructibleEtaleModule (X := (V)) (R)
  have : Q.IsSerreClass := constructibleSerre (R) (V)
  let r := (etaleModuleInverseImageAdj.{0,0} (R) v).unit.app L
  have : Mono r := mono_etaleModuleInverseImageAdj_unit_app (R) v L
  let h : L ⟶ B := r ≫ (D v).map triv.hom
  have : Mono h := inferInstanceAs (Mono (r ≫ (D v).map triv.hom))
  let H₂ := (H (-2:ℤ)).obj K.obj
  let a' : (I T.ι).obj H₂ ≅ (I t).obj L :=
    eqToIso (congrArg (fun m ↦ (I m).obj H₂) ft.symm) ≪≫ (etaleModuleInverseImageCompIso.{0,0} (R) t W.ι).app H₂
  let u := a'.hom ≫ (I t).map h ≫ e.hom
  have : Mono u := inferInstanceAs (Mono (a'.hom ≫ (I t).map h ≫ e.hom))
  let J := ShortComplex.mk u (cokernel.π u) (cokernel.condition u)
  have ex : J.ShortExact := ⟨ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel u)⟩
  have cok := Stacks.ConstantSheaf.isFiniteTypeLocallyConstantModuleSheaf_cokernel.{0,1,0,0} _ (R) u
    (locK (-2) (by decide) (by decide)) (isLocallyConstantWith_of_iso.{0} (R) _ e locB)
  let E := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (D T.ι)
  apply Q.prop_X₂_of_exact (E.exact_δ₂ ex 0)
  · exact Q.prop_of_iso ((D T.ι).rightDerivedZeroIsoSelf.app J.X₃).symm
      (vectorLisse_denseDirectImage_constructible k 3 (R) T nt _ cok)
  · apply Q.prop_of_iso (finitePrefix_rightDerivedDirectImageIso (R) v' T.ι C' 1)
    have fv : v' ≫ T.ι = (b ≫ s) ≫ π := by
      rw [← ft,← Category.assoc,← pullback.condition,Category.assoc,fac,Category.assoc]
    rw [fv]
    exact smoothProperModel_firstDirectImage_arbitraryBoundary k ℓ hi p π n (b ≫ s) a M fg

end DimensionGrowth.Fourier
