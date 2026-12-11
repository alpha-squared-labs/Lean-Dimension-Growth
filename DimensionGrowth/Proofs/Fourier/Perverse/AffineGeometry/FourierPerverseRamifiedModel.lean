/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseSmoothBoundary
import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperLineConstructibility
import StacksFrontier.Algebra.Homology.RightDerivedDeltaOne
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedDirectImageComposition

/-! Ordinary first direct images on a smooth proper model over an affine
base. The model may have exceptional fibres and the original cover can
ramify along the boundary. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
  Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "Λ" => ZMod ℓ
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (Λ) f
local notation "E" T:arg => unitSheaf (X := T) ℓ

/-- Proper pushforward of the constant residue sheaf is constructible in every degree on a Noetherian affine base. -/
theorem properResidueUnit {A : Type} [CommRing A] [IsNoetherianRing A]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of A)) [IsProper f] (n : ℕ) :
    IsConstructibleEtaleModule (Λ) (((D f).rightDerived n).obj (E X)) := by
  let site := BigEtaleSite.ofSet ({X,Spec (.of A)} : Set Scheme.{0})
  have hY : site.Contains (Spec (.of A)) := BigEtaleSite.contains_ofSet _ (by simp)
  exact (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf (Λ) site hY _).mpr
    (DimensionGrowth.Katz.properAffine_constructible f ℓ n)

variable {X U Y Z : Scheme.{0}} [IsNormal X] [IsIntegral X] [Nonempty U]
  (j : U ⟶ X) [IsOpenImmersion j] (g : X ⟶ Y) [IsNoetherian Y]

/-- The two outer terms of the low-degree Leray exact sequence control
ordinary degree one after removing a nonempty open's closed boundary. -/
theorem openStep_firstDirectImage (hprev : IsConstructibleEtaleModule (Λ) (((D g).rightDerived 1).obj (E X)))
    (hbd : IsConstructibleEtaleModule (Λ) ((D g).obj (((D j).rightDerived 1).obj (E U)))) :
    IsConstructibleEtaleModule (Λ) (((D (j ≫ g)).rightDerived 1).obj (E U)) := by
  let Q := IsConstructibleEtaleModule (X := Y) (Λ)
  have : Q.IsSerreClass := constructibleSerre (Λ) Y
  let e := Functor.rightDerivedIsoOfNatIso (etaleModuleDirectImageComp.{0,0} (Λ) j g _ rfl) 1
  apply Q.prop_of_iso (e.app (E U))
  apply Q.prop_X₂_of_exact (Stacks.Cohomology.RightDerivedDeltaOne.exact_edge_secondEdge (D j) (D g) (E U))
  · exact Q.prop_of_iso (((D g).rightDerived 1).mapIso (denseResidueUnitIso ℓ j)).symm hprev
  · exact hbd

variable (k : Type) [Field k] [IsAlgClosed k] (hi : IsUnit (ℓ : k))
  (p : X ⟶ Spec (.of k)) [QuasiCompact j] (i : Z ⟶ X) [IsClosedImmersion i] [CompactSpace Z]
  (comp : Set.range j.base = (Set.range i.base)ᶜ)

include hi comp in
/-- Arbitrary non-principal smooth strata can be removed successively.
Only the ordinary direct image of the rank-one boundary layer can enter. -/
theorem smoothBoundary_openStep_firstDirectImage (d c : ℕ) (hc : 0 < c)
    [SmoothOfRelativeDimension (d+c) p] [SmoothOfRelativeDimension d (i ≫ p)]
    (hprev : IsConstructibleEtaleModule (Λ) (((D g).rightDerived 1).obj (E X)))
    (hbd : c = 1 → IsConstructibleEtaleModule (Λ) ((D (i ≫ g)).obj (E Z))) :
    IsConstructibleEtaleModule (Λ) (((D (j ≫ g)).rightDerived 1).obj (E U)) := by
  let Q := IsConstructibleEtaleModule (X := Y) (Λ)
  have : Q.IsSerreClass := constructibleSerre (Λ) Y
  apply openStep_firstDirectImage ℓ j g hprev
  by_cases one : c=1
  · subst c
    obtain ⟨a,ma⟩ := smoothDivisor_firstDirectImage_mono k ℓ hi p j i comp d
    have e := (etaleModuleDirectImageComp.{0,0} (Λ) i g _ rfl).app (E Z)
    exact Q.prop_of_mono ((D g).map a) (Q.prop_of_iso e.symm (hbd rfl))
  · apply Q.prop_of_isZero
    exact (D g).map_isZero (smoothBoundary_firstDirectImage_isZero k ℓ hi p j i comp d c (by omega))

include hi comp in
/-- For any proper model over a Noetherian affine base with smooth
ambient scheme and smooth closed boundary of positive codimension, the
ordinary R¹ of the original composite is constructible at every positive
prime-power precision, on arbitrary finite constant coefficient modules. -/
theorem smoothProperModel_firstDirectImage {A : Type} [CommRing A] [IsNoetherianRing A]
    (π : X ⟶ Spec (.of A)) [IsProper π] (d c : ℕ) (hc : 0 < c)
    [SmoothOfRelativeDimension (d+c) p] [SmoothOfRelativeDimension d (i ≫ p)]
    (a : ℕ) (M : ModuleCat.{1} (ZMod (ℓ^(a+1)))) (fg : Module.Finite (ZMod (ℓ^(a+1))) M) :
    IsConstructibleEtaleModule (ZMod (ℓ^(a+1)))
      (((etaleModuleDirectImage.{0,0} (ZMod (ℓ^(a+1))) (j ≫ π)).rightDerived 1).obj
        ((constantSheaf U.smallEtaleTopology (ModuleCat.{1} (ZMod (ℓ^(a+1))))).obj M)) := by
  apply rightDerived_constant_primePower_of_residue ℓ a (j ≫ π) 1 _ M fg
  apply smoothBoundary_openStep_firstDirectImage ℓ j π k hi p i comp d c hc (properResidueUnit ℓ π 1)
  intro _
  let Q := IsConstructibleEtaleModule (X := Spec (.of A)) (Λ)
  have : Q.IsSerreClass := constructibleSerre (Λ) _
  exact Q.prop_of_iso ((D (i ≫ π)).rightDerivedZeroIsoSelf.app (E Z)) (properResidueUnit ℓ (i ≫ π) 0)

end DimensionGrowth.Fourier
