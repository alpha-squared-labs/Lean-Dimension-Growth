/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseGenericImageInduction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceModules
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.CoverTriangleModules
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI

/-! Finite radicial base changes and reduction of the source in the
generic ordinary-image induction, by topological invariance (Stacks 03SI). -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (Λ : Type) [CommRing Λ]
local notation "D" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "A" X:arg => EtaleModules.{0,0} Λ X
local notation "Con" => IsConstructibleEtaleModule Λ

/-- Ordinary images of arbitrary module sheaves are identified in a
commutative square whose vertical arrows are universal homeomorphisms. -/
def ordinaryImage_universalHomeomorphismIso {X Y X' Y' : Scheme.{0}}
    (j : X ⟶ Y) (j' : X' ⟶ Y') (u : Y' ⟶ Y) (v : X' ⟶ X)
    [UniversalHomeomorphism u] [UniversalHomeomorphism v] (w : v ≫ j = j' ≫ u)
    (F : A X) (q : ℕ) :
    (I u).obj (((D j).rightDerived q).obj F) ≅ ((D j').rightDerived q).obj ((I v).obj F) := by
  have := etaleModuleDirectImage_isEquivalence_of_universalHomeomorphism Λ u
  have := etaleModuleDirectImage_isEquivalence_of_universalHomeomorphism Λ v
  have := etaleModuleInverseImage_isEquivalence_of_universalHomeomorphism Λ v
  let G := (I v).obj F
  let unit : (D v).obj G ≅ F := ((asIso (etaleModuleInverseImageAdj Λ v).unit).app F).symm
  let m := etaleModuleDirectImageComp.{0,0} Λ j' u _ rfl ≪≫ (etaleModuleDirectImageComp.{0,0} Λ v j _ w.symm).symm
  let e := ((Functor.rightDerivedCompIso (D j') (D u) q).app G).symm ≪≫
    (Functor.rightDerivedIsoOfNatIso m q).app G ≪≫
    Functor.rightDerivedCompIsoOfPreservesInjectiveObjects (D v) (D j) G q ≪≫ ((D j).rightDerived q).mapIso unit
  exact (I u).mapIso e.symm ≪≫ ((asIso (etaleModuleInverseImageAdj Λ u).counit).app _)

variable [Finite Λ]

/-- A generic ordinary-image result after a finite universal homeomorphism
of the target descends to the original target. The source upstairs may
also have been reduced. The open downstairs is the image of the good open. -/
theorem hasGenericOrdinaryImages_of_radicial {X Y S X' Y' S' : Scheme.{0}} [IsNoetherian Y]
    (j : X ⟶ Y) (j' : X' ⟶ Y') (b : Y ⟶ S) (b' : Y' ⟶ S')
    (u : Y' ⟶ Y) [IsFinite u] [UniversalHomeomorphism u]
    (v : X' ⟶ X) [UniversalHomeomorphism v] (π : S' ⟶ S) (home : IsHomeomorph π)
    (w : v ≫ j = j' ≫ u) (fac : u ≫ b = b' ≫ π) (F : A X)
    (good : HasGenericOrdinaryImages Λ b' j' ((I v).obj F)) :
    HasGenericOrdinaryImages Λ b j F := by
  obtain ⟨B,nb,rows⟩ := good
  let W : S.Opens := ⟨π '' (B : Set S'),home.isOpenMap _ B.isOpen⟩
  let O := b ⁻¹ᵁ W
  let O' := u ⁻¹ᵁ O
  have eqO : O' = b' ⁻¹ᵁ B := by
    ext y
    change b (u y) ∈ π '' (B : Set S') ↔ b' y ∈ B
    rw [show b (u y) = π (b' y) from congrArg (fun h : Y' ⟶ S ↦ h y) fac]
    constructor
    · rintro ⟨x,hx,eq⟩
      exact home.injective eq ▸ hx
    · exact fun hx ↦ Set.mem_image_of_mem _ hx
  have : IsLocallyNoetherian Y := IsNoetherian.toIsLocallyNoetherian
  have : TopologicalSpace.NoetherianSpace O.toScheme := O.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian O.toScheme := ⟨⟩
  let t := u ∣_ O
  have : UniversalHomeomorphism t := Stacks.Etale.universalHomeomorphism_of_isPullback (isPullback_morphismRestrict u O)
  have := etaleModuleInverseImage_isEquivalence_of_universalHomeomorphism Λ t
  have := etaleModuleDirectImage_isEquivalence_of_universalHomeomorphism Λ t
  refine ⟨W,nb.image π,fun q ↦ ?_⟩
  let M := ((D j).rightDerived q).obj F
  let N := ((D j').rightDerived q).obj ((I v).obj F)
  have c : (Con) ((I O'.ι).obj N) := by rw [eqO]; exact rows q
  let e := (I O'.ι).mapIso (ordinaryImage_universalHomeomorphismIso Λ j j' u v w F q)
  have swap : O'.ι ≫ u = t ≫ O.ι := (morphismRestrict_ι u O).symm
  have h := (Con).prop_of_iso ((etaleModuleInverseImageCompIso Λ O'.ι u).app M).symm ((Con).prop_of_iso e.symm c)
  rw [swap] at h
  have pull := (Con).prop_of_iso ((etaleModuleInverseImageCompIso Λ t O.ι).app M) h
  have push := (Con).prop_of_iso ((D t).rightDerivedZeroIsoSelf.app _)
    (proper_higherDirectImage_constructible Λ t _ pull 0)
  exact (Con).prop_of_iso ((asIso (etaleModuleInverseImageAdj Λ t).unit).app _).symm push

end DimensionGrowth.Fourier
