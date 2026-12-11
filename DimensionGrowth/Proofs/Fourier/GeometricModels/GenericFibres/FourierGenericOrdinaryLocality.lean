/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseGenericComplexWindow
import all DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseGenericComplexWindow
import all DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseGenericImageInduction
import all DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseCoordinateDetection
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI

/-! Zariski localization of the ordinary-image induction on both the
parameter base and the ambient target. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "D" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "Con" => IsConstructibleEtaleModule Λ

private theorem chart_image {Y : Scheme.{0}} (U : Y.Opens) (V : U.toScheme.Opens)
    (F : EtaleModules.{0,0} Λ Y) (c : (Con) ((I V.ι).obj ((I U.ι).obj F))) :
    (Con) ((I (U.ι ''ᵁ V).ι).obj F) := by
  have h := constructible_on_image_open Λ (V.ι ≫ U.ι) F
    ((Con).prop_of_iso ((etaleModuleInverseImageCompIso Λ V.ι U.ι).app F).symm c)
  rwa [Scheme.Hom.opensRange_comp,V.opensRange_ι] at h

/-- An ordinary-image result on any open subscheme of the base gives an
ordinary-image result on the original base, using the image of the chosen
nonempty open. -/
theorem hasGenericOrdinaryImages_of_baseOpen {X Y S : Scheme.{0}} (b : Y ⟶ S) (j : X ⟶ Y)
    (F : EtaleModules.{0,0} Λ X) (B : S.Opens)
    (good : HasGenericOrdinaryImages Λ (b ∣_ B) (j ∣_ (b ⁻¹ᵁ B)) ((I (j ⁻¹ᵁ (b ⁻¹ᵁ B)).ι).obj F)) :
    HasGenericOrdinaryImages Λ b j F := by
  obtain ⟨W,ne,rows⟩ := good
  let U := b ⁻¹ᵁ B
  let V := (b ∣_ B) ⁻¹ᵁ W
  have fac : U.ι ''ᵁ V = b ⁻¹ᵁ (B.ι ''ᵁ W) := by
    ext y
    constructor
    · rintro ⟨y',hy,rfl⟩
      exact ⟨(b ∣_ B) y',hy,congrArg (fun f : U.toScheme ⟶ S ↦ f y') (morphismRestrict_ι b B)⟩
    · rintro ⟨z,hz,eq⟩
      let y' : U.toScheme := ⟨y,show b y ∈ B by rw [← eq]; exact z.2⟩
      have e : (b ∣_ B) y' = z := B.ι.isOpenEmbedding.injective
        ((congrArg (fun f : U.toScheme ⟶ S ↦ f y') (morphismRestrict_ι b B)).trans eq.symm)
      exact ⟨y',show (b ∣_ B) y' ∈ W by rw [e]; exact hz,rfl⟩
  refine ⟨B.ι ''ᵁ W,ne.image B.ι,fun q ↦ ?_⟩
  rw [← fac]
  exact chart_image Λ U V _ ((Con).prop_of_iso ((I V.ι).mapIso
    (openBaseChange_higherDirectImage Λ j U.ι (j ⁻¹ᵁ U).ι (j ∣_ U)
      (isPullback_morphismRestrict j U).flip F q)).symm (rows q))

/-- Generic ordinary images are local on a finite open cover of the
target. A finite intersection of good base opens works for all charts
and all cohomological degrees. -/
theorem hasGenericOrdinaryImages_of_targetCover {X Y S : Scheme.{0}} [IrreducibleSpace S]
    (b : Y ⟶ S) (j : X ⟶ Y) (F : EtaleModules.{0,0} Λ X)
    {ι : Type} [Finite ι] (O : ι → Y.Opens) (cover : ⨆ t, O t = ⊤)
    (good : ∀ t, HasGenericOrdinaryImages Λ ((O t).ι ≫ b) (j ∣_ O t) ((I (j ⁻¹ᵁ O t).ι).obj F)) :
    HasGenericOrdinaryImages Λ b j F := by
  classical
  let _ := Fintype.ofFinite ι
  choose W ne rows using good
  let B := Finset.univ.inf W
  let U := b ⁻¹ᵁ B
  have cov : (⨆ t, O t ⊓ U) = U := by rw [← iSup_inf_eq,cover,top_inf_eq]
  refine ⟨B,nonempty_inf_opens _ W ne,fun q ↦ ?_⟩
  let M := ((D j).rightDerived q).obj F
  change (Con) ((I U.ι).obj M)
  rw [← cov]
  apply constructible_on_union Λ M
  intro t
  let V := (O t).ι ⁻¹ᵁ U
  have small : V ≤ ((O t).ι ≫ b) ⁻¹ᵁ W t := fun _ h ↦ (Finset.inf_le (f := W) (Finset.mem_univ t)) h
  have c := constructible_on_smaller Λ _ small (rows t q)
  have h := chart_image Λ (O t) V M ((Con).prop_of_iso ((I V.ι).mapIso
    (openBaseChange_higherDirectImage Λ j (O t).ι (j ⁻¹ᵁ O t).ι (j ∣_ O t)
      (isPullback_morphismRestrict j (O t)).flip F q)).symm c)
  have eq : (O t).ι ''ᵁ V = O t ⊓ U := ((O t).ι.image_preimage_eq_opensRange_inf U).trans (by rw [(O t).opensRange_ι])
  rwa [eq] at h

end DimensionGrowth.Fourier
