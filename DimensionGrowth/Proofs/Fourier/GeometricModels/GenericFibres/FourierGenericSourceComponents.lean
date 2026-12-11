/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericPrimeToImages
import all DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseGenericComplexWindow
import all DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseCoordinateDetection
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseExtVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.FiniteEtaleAdjunction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.CurveTorsionStatementsClopen
import StacksFrontier.Topology.Noetherian.LocallyConnected

/-! Finite connected-component decomposition of ordinary higher images.
The components may shrink the integral base independently. -/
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
local notation "D" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "A" S:arg => EtaleModules.{0,0} Λ S
local notation "piece" W:arg => etaleModuleExtensionByZeroOfRestriction.{0,0} Λ (Scheme.Opens.ι W)

omit [Finite Λ] in
private theorem disjoint_piece_union {X Z : Scheme.{0}} (F : A X) (H : A X ⥤ A Z) [H.Additive]
    (P : ObjectProperty (A Z)) [P.IsSerreClass] (U V : X.Opens) (h : ∀ x : X, x ∉ U ⊓ V)
    (left : P (H.obj ((piece U).obj F))) (right : P (H.obj ((piece V).obj F))) :
    P (H.obj ((piece (U ⊔ V)).obj F)) := by
  have := preservesBinaryBiproducts_of_preservesBinaryProducts H
  have seq := Purity.shortExact_relativeCover Λ U V F
  have hz := isZero_etaleModuleExtensionByZeroOfRestriction_of_forall_notMem Λ _ h F
  let C := ShortComplex.biprodMayerVietoris
    ((Purity.openComparison Λ (inf_le_left : U ⊓ V ≤ U)).app F)
    ((Purity.openComparison Λ (inf_le_right : U ⊓ V ≤ V)).app F)
    ((Purity.openComparison Λ (le_sup_left : U ≤ U ⊔ V)).app F)
    ((Purity.openComparison Λ (le_sup_right : V ≤ U ⊔ V)).app F)
    (by rw [Purity.openComparison_comp,Purity.openComparison_comp])
  have : Mono C.g := seq.exact.mono_g (hz.eq_of_src _ _)
  have : Epi C.g := seq.epi_g
  have : IsIso C.g := isIso_of_mono_of_epi _
  exact P.prop_of_iso (H.mapIso (asIso C.g))
    (P.prop_of_iso (H.mapBiprod ((piece U).obj F) ((piece V).obj F)).symm (P.prop_biprod left right))

/-- Checking the ordinary images after restriction to connected clopen
subschemes suffices on any Noetherian source, including the empty one. -/
theorem hasGenericOrdinaryImages_of_sourceComponents {X Y S : Scheme.{0}}
    [TopologicalSpace.NoetherianSpace X] [IsNoetherian Y] [IrreducibleSpace S]
    (b : Y ⟶ S) (f : X ⟶ Y) (F : A X)
    (good : ∀ (O : X.Opens) [ConnectedSpace O.toScheme], IsClosed (O : Set X) →
      HasGenericOrdinaryImages Λ b (O.ι ≫ f) ((I O.ι).obj F)) :
    HasGenericOrdinaryImages Λ b f F := by
  classical
  let _ : DecidableEq (_root_.ConnectedComponents X) := Classical.decEq _
  have := TopologicalSpace.NoetherianSpace.finite_connectedComponents X
  let _ := Fintype.ofFinite (_root_.ConnectedComponents X)
  have : DiscreteTopology (_root_.ConnectedComponents X) := ConnectedComponents.discreteTopology_iff.mpr
    Stacks.AlgebraicGeometry.ProperGeomConnected.isOpen_connectedComponent_of_finite
  let W (t : Set (_root_.ConnectedComponents X)) : X.Opens :=
    ⟨ConnectedComponents.mk ⁻¹' t,(isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩
  have closed (c : _root_.ConnectedComponents X) : IsClosed (W {c} : Set X) :=
    isClosed_singleton.preimage ConnectedComponents.continuous_coe
  have one (c : _root_.ConnectedComponents X) : HasGenericOrdinaryImages Λ b ((W {c}).ι ≫ f)
      ((I (W {c}).ι).obj F) := by
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    let O := W {ConnectedComponents.mk x}
    have eq : (O : Set X) = connectedComponent x := connectedComponents_preimage_singleton
    have conn := isConnected_connectedComponent (x := x)
    rw [← eq] at conn
    have : ConnectedSpace O.toScheme := isConnected_iff_connectedSpace.mp conn
    exact good O (closed _)
  choose B ne rows using one
  let G := Finset.univ.inf B
  let V := b ⁻¹ᵁ G
  have : IsLocallyNoetherian Y := IsNoetherian.toIsLocallyNoetherian
  have : TopologicalSpace.NoetherianSpace V.toScheme := V.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian V.toScheme := ⟨⟩
  let P := IsConstructibleEtaleModule (X := V.toScheme) Λ
  have : P.IsSerreClass := constructibleSerre Λ V.toScheme
  refine ⟨G,nonempty_inf_opens _ B ne,fun q ↦ ?_⟩
  let H := (D f).rightDerived q ⋙ I V.ι
  have component (c : _root_.ConnectedComponents X) : P (H.obj ((piece (W {c})).obj F)) := by
    let O := W {c}
    have : IsClosedImmersion O.ι := isClosedImmersion_ι_of_isClosed O (closed c)
    let e := ((etaleModuleExtensionByZeroAdj.{0,0} Λ O.ι).leftAdjointUniq
      (etaleModuleDirectImageRestrictionAdj.{0,0} Λ O.ι)).app
        ((etaleModuleRestriction.{0,0} Λ O.ι).obj F)
    let cmp := finitePrefix_rightDerivedDirectImageIso Λ O.ι f _ q ≪≫
      ((D f).rightDerived q).mapIso ((D O.ι).mapIso
        ((etaleModuleInverseImageRestrictionIso.{0,0} Λ O.ι).app F) ≪≫ e.symm)
    exact P.prop_of_iso ((I V.ι).mapIso cmp) (constructible_on_smaller Λ _
      (fun _ hx ↦ (Finset.inf_le (f := B) (Finset.mem_univ c)) hx) (rows c q))
  have pieces (t : Finset (_root_.ConnectedComponents X)) : P (H.obj ((piece (W ↑t)).obj F)) := by
    induction t using Finset.cons_induction with
    | empty => exact P.prop_of_isZero (H.map_isZero
        (isZero_etaleModuleExtensionByZeroOfRestriction_of_forall_notMem Λ _ (fun x hx ↦ Finset.notMem_empty (ConnectedComponents.mk x) hx) F))
    | cons c t hc ih =>
      have eq : W ↑(Finset.cons c t hc) = W {c} ⊔ W ↑t := by
        ext x
        change ConnectedComponents.mk x ∈ (↑(Finset.cons c t hc) : Set _) ↔
          ConnectedComponents.mk x ∈ ({c} : Set _) ∨ ConnectedComponents.mk x ∈ t
        simp only [Finset.coe_cons,Set.mem_insert_iff,Set.mem_singleton_iff,Finset.mem_coe]
      rw [eq]
      apply disjoint_piece_union Λ F H P _ _ _ (component c) ih
      rintro x ⟨e,hx⟩
      have he : ConnectedComponents.mk x = c := e
      exact hc (he ▸ (show ConnectedComponents.mk x ∈ t from hx))
  let O := W ↑(Finset.univ : Finset (_root_.ConnectedComponents X))
  have := isIso_etaleModuleExtensionByZeroAdj_counit_of_forall_mem Λ O (fun _ ↦ Finset.mem_univ _) F
  exact P.prop_of_iso (H.mapIso (asIso ((etaleModuleExtensionByZeroAdj.{0,0} Λ O.ι).counit.app F))) (pieces _)

end DimensionGrowth.Fourier
