/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierArithmeticLissePurity
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.SmoothStratumOfClosed
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseExtVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleOpenClosedTriangle
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.FiniteTypeTwiceDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ClosedImmersionModuleBaseChange
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth

/-! Ext vanishing from any sheaf with support of bounded dimension into a
finite local system on a smooth integral variety. Noetherian induction
on the closed support allows singularities of arbitrary dimension. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
  Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable (N : ℕ) [NeZero N]
local notation "Λ" => ZMod N
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "D" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "R" f:arg => etaleModuleRestriction.{0,0} Λ f
local notation "F" X:arg => etaleModuleForgetAb.{0,0} Λ X
local notation "A" X:arg => EtaleModules.{0,0} Λ X
local notation "supp" P:arg => smallEtaleSupport ((F _).obj P)

omit [NeZero N] in
private theorem support_pullback_subset {X Y : Scheme.{0}} (v : Y ⟶ X) (P : A X) :
    (supp ((I v).obj P)) ⊆ v.base ⁻¹' (supp P) := by
  rintro x ⟨s,hs,live⟩
  exact ⟨s.map v,congrArg v.base hs,fun h ↦ live ((isZero_perverseStalk_pullback_iff Λ v s P).mpr h)⟩

omit [NeZero N] in
private theorem support_disjoint_open_isZero {X : Scheme.{0}} (V : X.Opens) (P : A X)
    (disj : Disjoint (V : Set X) (supp P)) : IsZero ((R V.ι).obj P) := by
  apply IsZero.of_iso _ ((etaleModuleInverseImageRestrictionIso.{0,0} Λ V.ι).app P).symm
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (F V.toScheme).map_injective
  apply IsZero.eq_of_src
  apply isZero_of_forall_isZero_smallEtaleStalkAb
  intro s
  by_contra live
  exact Set.disjoint_left.mp disj (s.hom default).property
    (support_pullback_subset N V.ι P ⟨s,rfl,live⟩)

omit [NeZero N] in
private theorem directImage_of_supported {X T : Scheme.{0}} (i : T ⟶ X) [IsClosedImmersion i]
    (P : A X) (inc : (supp P) ⊆ Set.range i.base) :
    IsIso ((etaleModuleInverseImageAdj.{0,0} Λ i).unit.app P) := by
  let U : X.Opens := ⟨(Set.range i.base)ᶜ,i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  obtain ⟨w,ex⟩ := shortExact_etaleModuleExtensionByZero_directImage Λ i U.ι U.range_ι P
  apply ex.isIso_g_iff.mpr
  apply (etaleModuleExtensionByZero.{0,0} Λ U.ι).map_isZero
  exact support_disjoint_open_isZero N U P (Set.disjoint_left.mpr fun _ ho h ↦ ho (inc h))

omit [NeZero N] in
private theorem support_closed_quotient {X Z : Scheme.{0}} (U : X.Opens)
    (i : Z ⟶ X) [IsClosedImmersion i] (r : Set.range U.ι.base = (Set.range i.base)ᶜ)
    (P : A X) : (supp ((D i).obj ((I i).obj P))) ⊆ (supp P) ∩ (U : Set X)ᶜ := by
  let Q := (D i).obj ((I i).obj P)
  let u := (etaleModuleInverseImageAdj.{0,0} Λ i).unit.app P
  obtain ⟨_,seq⟩ := shortExact_etaleModuleExtensionByZero_directImage Λ i U.ι r P
  have : Epi u := seq.epi_g
  have outside := isZero_etaleModuleInverseImage_directImage Λ i U.ι r ((I i).obj P)
  have outside' := ((F U.toScheme).map_isZero outside).of_iso
    ((etaleModuleForgetInverseImageIso.{0,0} Λ U.ι).app Q)
  have h := smallEtaleSupport_subset_compl_range_of_isZero U.ι ((F X).obj Q) outside'
  rw [U.range_ι] at h
  intro x hx
  refine ⟨?_,h hx⟩
  obtain ⟨s,hs,live⟩ := hx
  exact ⟨s,hs,fun z ↦ live (IsZero.of_epi ((smallEtaleStalkAb s.hom).map ((F X).map u)) z)⟩

/-- A sheaf supported in any closed subset of dimension at most s of a
smooth integral m-fold has no Ext into a finite local system in degrees
below 2(m-s). Neither the source nor its support needs to be smooth. -/
theorem ext_lisse_vanish_of_support_dimension (k : Type) [Field k] [PerfectField k]
    {X : Scheme.{0}} [IsNoetherian X] [IsIntegral X]
    (p : X ⟶ Spec (.of k)) (m : ℕ) [SmoothOfRelativeDimension m p] (hi : IsUnit (N : k))
    (L : A X) (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ X.smallEtaleTopology L)
    (s q : ℕ) (hq : q < 2*(m-s)) (Z : TopologicalSpace.Closeds X)
    (dim : topologicalKrullDim (Z : Set X) ≤ s) (P : A X) (inc : (supp P) ⊆ (Z : Set X)) :
    Subsingleton (Ext.{1} P L q) := by
  classical
  have : Smooth p := SmoothOfRelativeDimension.smooth m p
  have : IsNormal (Spec (.of k)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal X := isNormal_of_smooth p
  revert dim P
  apply (wellFounded_lt (α := TopologicalSpace.Closeds X)).induction Z
  clear Z
  intro Z ih dim P inc
  by_cases ne : (Z : Set X).Nonempty
  · obtain ⟨U,T,i,ci,e,sm,nt,_,range⟩ :=
      exists_smoothOfRelativeDimension_closedImmersion_of_isClosed p _ Z.isClosed ne
    have sub : Set.range (i ≫ U.ι).base ⊆ (Z : Set X) := range ▸ Set.inter_subset_left
    have nonemptyU : Nonempty U.toScheme := ⟨i (Classical.choice nt)⟩
    have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
    have : IsNormal U.toScheme := isNormal_of_smooth U.ι
    have : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian U.ι
    have : CompactSpace U.toScheme :=
      isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (U : Set X))
    have : IsNoetherian U.toScheme := ⟨⟩
    have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace i
    have dT := (i ≫ U.ι).isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq
    have small := dT.le.trans ((topologicalKrullDim_le_of_subset sub).trans dim)
    rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field e (i ≫ U.ι ≫ p)] at small
    have es : e ≤ s := by exact_mod_cast small
    have : SmoothOfRelativeDimension (e+(m-e)) (U.ι ≫ p) := by
      rw [show e+(m-e)=m by omega]
      exact SmoothOfRelativeDimension.etale_comp m U.ι p
    let P' := (I U.ι).obj P
    have inc' : (supp P') ⊆ Set.range i.base := by
      intro x hx
      have hxZ := inc (support_pullback_subset N U.ι P hx)
      have hit : U.ι x ∈ Set.range (i ≫ U.ι).base := range ▸ ⟨hxZ,x.property⟩
      obtain ⟨t,ht⟩ := hit
      exact ⟨t,U.ι.isOpenEmbedding.injective ht⟩
    have idP := directImage_of_supported N i P' inc'
    let recog := asIso ((etaleModuleInverseImageAdj.{0,0} Λ i).unit.app P')
    let cmp := etaleModuleInverseImageRestrictionIso.{0,0} Λ U.ι
    have lU := isFiniteTypeLocallyConstant_etaleModuleInverseImage_of_hom U.ι Λ L loc
    have extU := arithmeticSmoothClosed_ext_lisse k N hi (U.ι ≫ p) i e (m-e)
      ((I i).obj P') ((I U.ι).obj L) lU q (by omega)
    have vanish := Stacks.CohomologyVanishing.subsingleton_ext_of_iso_source
      (recog.symm ≪≫ cmp.app P) q extU
    have : Subsingleton (Ext.{1} ((R U.ι).obj P) ((R U.ι).obj L) q) :=
      Stacks.CohomologyVanishing.subsingleton_ext_of_iso_target (cmp.app L) q vanish
    have openTerm := (Stacks.ExtAdjunction.extMap_bijective (etaleModuleExtensionByZeroAdj.{0,0} Λ U.ι)
      ((R U.ι).obj P) L q).surjective.subsingleton
    let C := Scheme.IdealSheafData.vanishingIdeal (⟨(U : Set X)ᶜ,U.isOpen.isClosed_compl⟩ : TopologicalSpace.Closeds X)
    let j := C.subschemeι
    have r : Set.range U.ι.base = (Set.range j.base)ᶜ := by
      rw [U.range_ι,Scheme.IdealSheafData.range_subschemeι_vanishingIdeal]; exact (compl_compl _).symm
    let Z' : TopologicalSpace.Closeds X := ⟨(Z : Set X) ∩ (U : Set X)ᶜ,Z.isClosed.inter U.isOpen.isClosed_compl⟩
    have lt : Z' < Z := lt_of_le_not_ge (show Z' ≤ Z from Set.inter_subset_left) (by
      intro le
      let t := Classical.choice nt
      have mem := range ▸ Set.mem_range_self (f := (i ≫ U.ι).base) t
      exact (le mem.1).2 mem.2)
    have closedTerm := ih Z' lt ((topologicalKrullDim_le_of_subset (show (Z' : Set X) ⊆ Z from lt.le)).trans dim)
      ((D j).obj ((I j).obj P))
      ((support_closed_quotient N U j r P).trans (Set.inter_subset_inter_left _ inc))
    obtain ⟨w,seq⟩ := shortExact_etaleModuleExtensionByZero_directImage Λ j U.ι r P
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y,hy⟩ := Ext.contravariant_sequence_exact₂ seq L x (openTerm.elim _ _)
    simpa [closedTerm.elim y 0] using hy.symm
  · have zero : IsZero P := by
      apply (IsZero.iff_id_eq_zero _).mpr
      apply (F X).map_injective
      apply IsZero.eq_of_src
      apply isZero_of_forall_isZero_smallEtaleStalkAb
      intro s
      by_contra h
      exact ne ⟨_,inc ⟨s,rfl,h⟩⟩
    apply subsingleton_of_forall_eq 0
    intro x
    rw [← Ext.mk₀_id_comp x,zero.eq_of_src (𝟙 P) 0,Ext.mk₀_zero,Ext.zero_comp]

end DimensionGrowth.Fourier
