/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseThreeSpaceSmoothModel
public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseStratumFiniteDirect
import StacksFrontier.Algebra.Homology.RightDerivedCoEdge
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedDirectImageComposition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.FiniteDirectImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafEffacementCriterion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LowerShriekAffineLine.ConstructibleDescent
import StacksFrontier.Homology.DerivedIndexing.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.InverseImageNoPunctualSections
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-! Descent of ordinary R¹ from a generically finite smooth alteration. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
  Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "Λ" => ZMod ℓ
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (Λ) f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} (Λ) f
local notation "E" T:arg => unitSheaf (X := T) ℓ

/-- Shrinking a normal integral source is enough to test constructibility
of its ordinary R¹ with constant prime-field coefficients. -/
theorem firstResidue_constructible_of_denseOpen {U X Y : Scheme.{0}} [IsIntegral X] [IsNormal X]
    [Nonempty U] [IsNoetherian Y] (s : U ⟶ X) [IsOpenImmersion s] [QuasiCompact s]
    (f : X ⟶ Y) (c : IsConstructibleEtaleModule (Λ) (((D (s ≫ f)).rightDerived 1).obj (E U))) :
    IsConstructibleEtaleModule (Λ) (((D f).rightDerived 1).obj (E X)) := by
  let Q := IsConstructibleEtaleModule (X:=Y) (Λ)
  have : Q.IsSerreClass := constructibleSerre (Λ) Y
  let a := (Stacks.Cohomology.RightDerivedEdge.edge (D s) (D f) 1).app (E U)
  have : Mono a := Stacks.Cohomology.RightDerivedCoEdge.mono_edge_app_one (D s) (D f) (E U)
  let e := Functor.rightDerivedIsoOfNatIso (etaleModuleDirectImageComp.{0,0} (Λ) s f _ rfl) 1
  exact Q.prop_of_iso (((D f).rightDerived 1).mapIso (denseResidueUnitIso ℓ s))
    (Q.prop_of_mono a (Q.prop_of_iso (e.app (E U)).symm c))

private theorem alterationFiniteUnit {T U : Scheme.{0}} [IsNoetherian U] (v : T ⟶ U) [IsFinite v] :
    IsConstructibleEtaleModule (Λ) ((D v).obj (E T)) := by
  let M := ModuleCat.of (Λ) (ULift.{1} (Λ))
  have fg : Module.Finite (Λ) M := Module.Finite.equiv (ULift.moduleEquiv (R:=Λ) (M:=Λ)).symm
  have : IsLocallyNoetherian U := AlgebraicGeometry.IsNoetherian.toIsLocallyNoetherian
  have : LocallyOfFiniteType v := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType v).mp ‹IsFinite v›).2
  have : LocallyOfFinitePresentation v := AlgebraicGeometry.instLocallyOfFinitePresentationOfIsLocallyNoetherianOfLocallyOfFiniteType v
  let B := BigEtaleSite.ofSet ({T,U} : Set Scheme.{0})
  have ht : B.Contains T := BigEtaleSite.contains_ofSet _ (by simp)
  have hu : B.Contains U := BigEtaleSite.contains_ofSet _ (by simp)
  let f : B.obj T ht ⟶ B.obj U hu := ObjectProperty.homMk v
  have : IsFinite (B.inclusion.map f) := inferInstanceAs (IsFinite v)
  have : LocallyOfFinitePresentation (B.inclusion.map f) := inferInstanceAs (LocallyOfFinitePresentation v)
  have : CompactSpace (B.obj T ht).obj := QuasiCompact.compactSpace_of_compactSpace v
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian v
  have : QuasiSeparatedSpace (B.obj T ht).obj := inferInstanceAs (QuasiSeparatedSpace T)
  exact (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf (Λ) B hu _).mpr
    (isConstructibleEtaleModule_directImage_of_isFinite B (Λ) f
      (isConstructibleEtaleModule_constantSheaf_of_finite B (B.obj T ht) (Λ) M fg))

private theorem alterationOpenNoetherian {A B : Scheme.{0}} [IsNoetherian B] (u : A ⟶ B)
    [IsOpenImmersion u] : IsNoetherian A := by
  have : IsLocallyNoetherian B := AlgebraicGeometry.IsNoetherian.toIsLocallyNoetherian
  have : IsLocallyNoetherian A := isLocallyNoetherian_of_isOpenImmersion u
  have : TopologicalSpace.NoetherianSpace A := u.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  have : CompactSpace A := inferInstance
  exact ⟨⟩

variable (k : Type) [Field k] [IsAlgClosed k] (m : ℕ) (hi : IsUnit (ℓ : k))
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))

include hi in
/-- A finite surjection from an open of a smooth proper model over just
one nonempty open of the source suffices. The finite map may be ramified
and its degree may be divisible by the coefficient prime. -/
theorem stratum_firstResidue_of_genericFiniteModel {S X U T : Scheme.{0}}
    [IsNoetherian S] [IsNormal S] [IsIntegral S] [IsIntegral X] [Nonempty U]
    (j : S ⟶ (V)) [IsSeparated j] [LocallyQuasiFinite j] [LocallyOfFiniteType j] [QuasiCompact j]
    (s : U ⟶ S) [IsOpenImmersion s] (v : T ⟶ U) [IsFinite v] [Surjective v]
    (t : T ⟶ X) [IsOpenImmersion t] (π : X ⟶ (V)) [IsProper π]
    (fac : v ≫ s ≫ j = t ≫ π) (p : X ⟶ Spec (.of k)) (n : ℕ) [SmoothOfRelativeDimension n p] :
    IsConstructibleEtaleModule (Λ) (((D j).rightDerived 1).obj (E S)) := by
  have : IsNoetherian U := alterationOpenNoetherian s
  have : IsIntegral U := isIntegral_of_isOpenImmersion s
  have : IsNormal U := isNormal_of_smooth s
  let B := (D v).obj (E T)
  have cb : IsConstructibleEtaleModule (Λ) B := alterationFiniteUnit ℓ v
  obtain ⟨O,no,loc,_⟩ := exists_opens_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule (Λ) cb cb
  let w := O.ι ≫ s
  let g := w ≫ j
  have : Nonempty O.toScheme := no.to_subtype
  have : IsNoetherian O.toScheme := alterationOpenNoetherian O.ι
  have : IsIntegral O.toScheme := isIntegral_of_isOpenImmersion O.ι
  have : IsNormal O.toScheme := isNormal_of_smooth O.ι
  have : IsOpenImmersion w := inferInstanceAs (IsOpenImmersion (O.ι ≫ s))
  let b := pullback.fst v O.ι
  let u := pullback.snd v O.ι
  have : IsFinite u := inferInstanceAs (IsFinite (pullback.snd v O.ι))
  have : Surjective u := inferInstanceAs (Surjective (pullback.snd v O.ι))
  have : IsOpenImmersion b := inferInstanceAs (IsOpenImmersion (pullback.fst v O.ι))
  have : Nonempty (pullback v O.ι).carrier := ⟨Classical.choose (u.surjective (Classical.choice (inferInstance : Nonempty O.toScheme)))⟩
  let M := ModuleCat.of (Λ) (ULift.{1} (Λ))
  have fg : Module.Finite (Λ) M := Module.Finite.equiv (ULift.moduleEquiv (R:=Λ) (M:=Λ)).symm
  let C := (E (pullback v O.ι))
  let e : (I O.ι).obj B ≅ (D u).obj C :=
    etaleModuleInverseImageDirectImageIsoOfIsFinite (Λ) v O.ι b u (IsPullback.of_hasPullback _ _) (E T) ≪≫
      (D u).mapIso ((etaleModuleInverseImageConstantIso.{0,0} (Λ) b).app M)
  let a := (etaleModuleInverseImageAdj.{0,0} (Λ) u).unit.app (E O.toScheme)
  have : Mono a := mono_etaleModuleInverseImageAdj_unit_app (Λ) u _
  let h := a ≫ (D u).map ((etaleModuleInverseImageConstantIso.{0,0} (Λ) u).app M).hom
  have : Mono h := inferInstanceAs (Mono (a ≫ (D u).map ((etaleModuleInverseImageConstantIso.{0,0} (Λ) u).app M).hom))
  let K := ShortComplex.mk h (cokernel.π h) (cokernel.condition h)
  have ex : K.ShortExact := ⟨ShortComplex.exact_cokernel _⟩
  have lc := Stacks.ConstantSheaf.isFiniteTypeLocallyConstantModuleSheaf_cokernel.{0,1,0,0} _ (Λ) h
    (Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_constantSheaf _ M fg)
    (isLocallyConstantWith_of_iso.{0} (Λ) _ e loc)
  apply firstResidue_constructible_of_denseOpen ℓ w j
  let Q := IsConstructibleEtaleModule (X:=(V)) (Λ)
  have : Q.IsSerreClass := constructibleSerre (Λ) (V)
  let δ := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (D g)
  apply Q.prop_X₂_of_exact (δ.exact_δ₂ ex 0)
  · exact Q.prop_of_iso ((D g).rightDerivedZeroIsoSelf.app K.X₃).symm
      (vectorStratum_lisseDirectImage_constructible k m (Λ) g _ lc)
  · apply Q.prop_of_iso (finitePrefix_rightDerivedDirectImageIso (Λ) u g C 1)
    have eq : u ≫ g = (b ≫ t) ≫ π := by
      simp only [g,w,Category.assoc]
      rw [← Category.assoc,← pullback.condition,Category.assoc,fac]
    rw [eq]
    have e' := smoothProperModel_firstDirectImage_arbitraryBoundary k ℓ hi p π n (b ≫ t) 0
    rw [show ℓ^(0+1) = ℓ by simp] at e'
    exact e' M fg

include hi in
/-- A smooth alteration of a finite normal model gives ordinary first-image
finiteness on its original open. The alteration need only be finite somewhere:
the dense open, its pullback, and descent to the original source are constructed here. -/
theorem finiteModel_open_firstResidue_of_smoothAlteration {S N X : Scheme.{0}}
    [IsNoetherian S] [IsNormal S] [IsIntegral S] [IsIntegral N] [IsIntegral X]
    (i : S ⟶ N) [IsOpenImmersion i] (π : N ⟶ (V)) [IsFinite π]
    (b : X ⟶ N) [IsProper b] [IsDominant b]
    (fin : ∃ O : N.Opens, (O : Set N).Nonempty ∧ IsFinite (b ∣_ O))
    (p : X ⟶ Spec (.of k)) (n : ℕ) [SmoothOfRelativeDimension n p] :
    IsConstructibleEtaleModule (Λ) (((D (i ≫ π)).rightDerived 1).obj (E S)) := by
  obtain ⟨O,no,fo⟩ := fin
  have : Surjective b := surjective_of_isDominant_of_isClosed_range b b.isClosedMap.isClosed_range
  let U := i ⁻¹ᵁ O
  have : Nonempty U.toScheme := by
    obtain ⟨_,⟨s,rfl⟩,mem⟩ := nonempty_preirreducible_inter i.isOpenMap.isOpen_range O.isOpen
      (Set.range_nonempty _) no
    exact ⟨⟨s,mem⟩⟩
  let t := i ∣_ O
  let f := b ∣_ O
  have : IsOpenImmersion t := inferInstanceAs (IsOpenImmersion (i ∣_ O))
  have : IsFinite f := fo
  have : Surjective f := ⟨by
    intro x
    obtain ⟨y,hy⟩ := b.surjective x.val
    exact ⟨⟨y,show b y ∈ O from hy.symm ▸ x.property⟩,Subtype.ext ((morphismRestrict_base_coe b O _).trans hy)⟩⟩
  let v := pullback.snd f t
  let s := pullback.fst f t ≫ (b ⁻¹ᵁ O).ι
  have : IsFinite v := inferInstanceAs (IsFinite (pullback.snd f t))
  have : Surjective v := inferInstanceAs (Surjective (pullback.snd f t))
  have : IsOpenImmersion s := inferInstanceAs (IsOpenImmersion (pullback.fst f t ≫ (b ⁻¹ᵁ O).ι))
  apply stratum_firstResidue_of_genericFiniteModel ℓ k m hi (i ≫ π) U.ι v s (b ≫ π) _ p n
  change pullback.snd f t ≫ U.ι ≫ i ≫ π = (pullback.fst f t ≫ (b ⁻¹ᵁ O).ι) ≫ b ≫ π
  rw [← morphismRestrict_ι_assoc i O,← Category.assoc]
  rw [← pullback.condition,Category.assoc,morphismRestrict_ι_assoc,Category.assoc]

end DimensionGrowth.Fourier
