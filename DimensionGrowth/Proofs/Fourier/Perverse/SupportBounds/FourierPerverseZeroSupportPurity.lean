/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.SupportBounds.FourierPerverseThreeSpaceOpenGluing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.GlobalPurity
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleOpenClosedTriangle
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import StacksFrontier.AlgebraicGeometry.ProperSectionsGeom.FiniteReducedEtale
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ZeroUnconditional
import StacksFrontier.Topology.Sober.Generization
import StacksFrontier.Topology.Spectral.BijectionHomeomorph

/-! A constructible sheaf carried by closed points is the direct image
from a finite reduced zero-dimensional subscheme. Global purity supplies
the low Ext groups for residue characteristic invertible in the field. -/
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
set_option maxHeartbeats 600000
variable (k : Type) [Field k] [PerfectField k] (Λ : Type) [CommRing Λ] [Finite Λ]
  {X : Scheme.{0}} [IsNoetherian X] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
local notation "A" => EtaleModules.{0,0} Λ X
local notation "supp" F:arg => smallEtaleSupport ((etaleModuleForgetAb.{0,0} Λ X).obj F)

/-- A constructible sheaf supported on closed points comes from an
actual closed subscheme finite étale over the perfect ground field. -/
theorem exists_finiteEtaleSupport_directImage (M : A) (hc : IsConstructibleEtaleModule Λ M)
    (cl : ∀ x ∈ (supp M), IsClosed ({x} : Set X)) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ X), IsClosedImmersion i ∧ IsFinite (i ≫ p) ∧
      Etale (i ≫ p) ∧ ∃ G : EtaleModules.{0,0} Λ Z, Nonempty (M ≅ (etaleModuleDirectImage.{0,0} Λ i).obj G) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : QuasiSeparatedSpace X := AlgebraicGeometry.IsLocallyNoetherian.quasiSeparatedSpace (X := X)
  have : SpectralSpace X := Scheme.spectralSpace_of_compactSpace_quasiSeparatedSpace _
  let S := (supp M)
  have hs : IsClosed S := by
    apply closure_subset_iff_isClosed.mp
    intro y hy
    obtain ⟨x,hx,hxy⟩ := (constructibleModule_smallSupport Λ M hc).exists_mem_specializes_of_mem_closure hy
    have hyx := specializes_iff_mem_closure.mp hxy
    rw [(cl x hx).closure_eq] at hyx
    have eq : y=x := hyx
    exact eq ▸ hx
  let T : TopologicalSpace.Closeds X := ⟨S,hs⟩
  let I := Scheme.IdealSheafData.vanishingIdeal T
  let Z := I.subscheme
  let i : Z ⟶ X := I.subschemeι
  have r : Set.range i.base = S := Scheme.IdealSheafData.range_subschemeι_vanishingIdeal T
  have : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace i
  have : IsNoetherian Z := ⟨⟩
  have : T1Space Z := ⟨fun z ↦ by
    have mem : i z ∈ S := r ▸ Set.mem_range_self z
    have h := (cl (i z) mem).preimage i.continuous
    have eq : i.base ⁻¹' {i z} = {z} := by ext u; exact i.isClosedEmbedding.injective.eq_iff
    rwa [eq] at h⟩
  have : Finite Z := Set.finite_univ_iff.mp (Set.Finite.subset
    (genericPoints.finite (finite_irreducibleComponents_of_isNoetherian (X := Z))) (fun z _ ↦
      TopologicalSpace.mem_genericPoints_of_forall_specializes_eq fun _ h ↦ specializes_iff_eq.mp h))
  have : LocallyQuasiFinite (i ≫ p) := locallyQuasiFinite_iff_finite_preimage_singleton.2 (fun _ ↦ Set.toFinite _)
  have : IsFinite (i ≫ p) := IsFinite.of_locallyQuasiFinite _
  have : IsReduced Z := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal T
  let O : X.Opens := ⟨Sᶜ,hs.isOpen_compl⟩
  have hij : Set.range O.ι.base = (Set.range i.base)ᶜ := by rw [r,O.range_ι]; rfl
  obtain ⟨w,ex⟩ := shortExact_etaleModuleExtensionByZero_directImage Λ i O.ι hij M
  have z : IsZero ((etaleModuleInverseImage.{0,0} Λ O.ι).obj M) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (etaleModuleForgetAb.{0,0} Λ O.toScheme).map_injective
    apply IsZero.eq_of_src
    apply isZero_of_forall_isZero_smallEtaleStalkAb
    intro s
    apply (isZero_perverseStalk_pullback_iff Λ O.ι s M).mpr
    by_contra live
    exact (s.hom default).property (show O.ι (s.hom default) ∈ S from ⟨s.map O.ι,rfl,live⟩)
  have u := ex.isIso_g_iff.mpr ((etaleModuleExtensionByZero.{0,0} Λ O.ι).map_isZero
    (z.of_iso ((etaleModuleInverseImageRestrictionIso.{0,0} Λ O.ι).app M).symm))
  exact ⟨Z,i,inferInstance,inferInstance,
    Stacks.AlgebraicGeometry.ProperSectionsGeom.etale_of_isFinite_of_isReduced _,
    _,⟨asIso ((etaleModuleInverseImageAdj.{0,0} Λ i).unit.app M)⟩⟩

variable [IsAlgClosed k]

open Stacks.EtaleCohomology.Purity Stacks.EtaleCohomology.Purity.Gysin in
omit [PerfectField k] [AlgebraicGeometry.IsNoetherian X] [LocallyOfFiniteType p] in
/-- The vanishing half of smooth-pair purity holds for every nonzero
invertible modulus. Glue the local purity classes over the compact support
and restrict the source to the resulting open cover. -/
theorem smoothClosed_ext_unit_below_codimension (N : ℕ) [NeZero N] (hi : IsUnit (N : k))
    {T : Scheme.{0}} [CompactSpace T] (i : T ⟶ X) [IsClosedImmersion i] (e c : ℕ)
    [SmoothOfRelativeDimension (e+c) p] [SmoothOfRelativeDimension e (i ≫ p)]
    (G : EtaleModules.{0,0} (ZMod N) T) (q : ℕ) (hq : q < 2*c) :
    Subsingleton (Ext.{1} ((etaleModuleDirectImage.{0,0} (ZMod N) i).obj G)
      (unitSheaf (X := X) N) q) := by
  have : Smooth (i ≫ p) := SmoothOfRelativeDimension.smooth e _
  have hx : ∀ x : T, ∃ O : T.Opens, x ∈ O ∧ IsPreirreducible (O : Set T) ∧
      ∃ a : Ext ((etaleModuleDirectImage.{0,0} (ZMod N) i).obj (localUnit (N := N) O))
        (unitSheaf (X := X) N) (2*c), IsLocalPurityClass i O a := by
    intro x
    obtain ⟨U,hxU,γ,hγ⟩ := localPurityFun k N hi X T p i e c x
    obtain ⟨a,ha⟩ := exists_isLocalPurityClass_of_isPurityClassFun i U γ hγ
    obtain ⟨V,hV,hxV,hVirr⟩ := exists_isOpen_isIrreducible_of_smooth (i ≫ p) x
    exact ⟨i ⁻¹ᵁ U ⊓ ⟨V,hV⟩,⟨hxU,hxV⟩,
      hVirr.2.open_subset (i ⁻¹ᵁ U ⊓ ⟨V,hV⟩).isOpen (fun _ hy ↦ hy.2),_,ha.restrict i inf_le_left⟩
  choose O hxO hO ha using hx
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (O x : Set T))
    (fun x ↦ (O x).isOpen) (fun x _ ↦ Set.mem_iUnion.2 ⟨x,hxO x⟩)
  obtain ⟨γ,hγ⟩ := exists_isLocalPurityClass_finset_sup i O hO ha t
  let W := t.sup O
  have cover : ∀ x : T, x ∈ W := by
    intro x
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact (Finset.le_sup hy : O y ≤ W) hxy
  have := isIso_counit_extensionByZeroAdj_of_forall_mem (N := N) W cover G
  let iso := asIso ((etaleModuleExtensionByZeroAdj.{0,0} (ZMod N) W.ι).counit.app G)
  exact Stacks.CohomologyVanishing.subsingleton_ext_of_iso_source
    ((etaleModuleDirectImage.{0,0} (ZMod N) i).mapIso iso) q
    ((hγ ((etaleModuleRestriction.{0,0} (ZMod N) W.ι).obj G)).2 q hq)

/-- Global cohomological purity kills Ext out of a sheaf supported at
closed points in all degrees below twice the smooth dimension. -/
theorem closedStalks_ext_unit_vanish (ℓ : ℕ) [NeZero ℓ] (hi : IsUnit (ℓ : k))
    (d : ℕ) [SmoothOfRelativeDimension d p]
    (M : EtaleModules.{0,0} (ZMod ℓ) X) (hc : IsConstructibleEtaleModule (ZMod ℓ) M)
    (cl : ∀ x ∈ smallEtaleSupport ((etaleModuleForgetAb.{0,0} (ZMod ℓ) X).obj M), IsClosed ({x} : Set X))
    (q : ℕ) (hq : q < 2*d) : Subsingleton (Ext.{1} M (unitSheaf (X := X) ℓ) q) := by
  obtain ⟨Z,i,closed,fin,et,G,⟨e⟩⟩ := exists_finiteEtaleSupport_directImage k (ZMod ℓ) p M hc cl
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (i ≫ p)
  have : SmoothOfRelativeDimension (0+d) p := by simpa
  exact Stacks.CohomologyVanishing.subsingleton_ext_of_iso_source e.symm q
    (smoothClosed_ext_unit_below_codimension k p ℓ hi i 0 d G q hq)

end DimensionGrowth.Fourier
