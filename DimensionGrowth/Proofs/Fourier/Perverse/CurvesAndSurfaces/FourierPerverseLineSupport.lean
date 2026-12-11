/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseAmplitude
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierSupportCoordinates
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.PunctualEtaleModule
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.ZeroStalkAtGenericPoint
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.SpecializationTrdeg
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! On the affine line an upper perverse support bound is ordinary boundedness together with
punctuality of the top cohomology sheaf. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ]
local notation "U" X:arg => etaleModuleForgetAb.{0,0} Λ X

/-- Pullback to a geometric point commutes with pullback of coefficients along a scheme map. -/
theorem isZero_perverseStalk_pullback_iff {X Y : Scheme.{0}} (f : X ⟶ Y) (s : GeometricPoint X)
    (M : EtaleModules.{0,0} Λ Y) :
    IsZero ((smallEtaleStalkAb s.hom).obj ((U X).obj ((etaleModuleInverseImage.{0,0} Λ f).obj M))) ↔
      IsZero ((smallEtaleStalkAb (s.hom ≫ f)).obj ((U Y).obj M)) := by
  let a := (smallEtaleStalkAb s.hom).mapIso ((etaleModuleForgetInverseImageIso.{0,0} Λ f).app M).symm
  let c := Adjunction.leftAdjointUniq (etaleAbelianInverseImageDirectImageAdj.{0,0} f) (smallEtaleAdjunctionAb f)
  let e := a ≪≫ (smallEtaleStalkAb s.hom).mapIso (c.app ((U Y).obj M)) ≪≫
    (smallEtaleStalkPullbackAbIso f s.hom).app ((U Y).obj M)
  exact ⟨fun h ↦ h.of_iso e.symm,fun h ↦ h.of_iso e⟩

/-- A constructible sheaf on an integral qcqs scheme vanishes on a nonempty open precisely when
every geometric stalk above the generic point vanishes. -/
theorem punctual_iff_genericStalks [IsNoetherianRing Λ] {X : Scheme.{0}} [IsIntegral X]
    [CompactSpace X] [QuasiSeparatedSpace X] (M : EtaleModules.{0,0} Λ X)
    (hc : IsConstructibleEtaleModule Λ M) : IsPunctualEtaleModule Λ M ↔
      ∀ s : GeometricPoint X, s.hom default = genericPoint X →
        IsZero ((smallEtaleStalkAb s.hom).obj ((U X).obj M)) := by
  constructor
  · rintro ⟨V,j,hj,hV,hz⟩ s hs
    have hη := ((genericPoint_spec X).mem_open_set_iff j.isOpenEmbedding.isOpen_range).mpr
      (by simpa using Set.range_nonempty j.base)
    have hr : Set.range s.hom.base ⊆ Set.range j.base := by
      rintro _ ⟨x,rfl⟩
      rwa [Subsingleton.elim x default, hs]
    let u : GeometricPoint V := { s with hom := IsOpenImmersion.lift j s.hom hr }
    have z := (isZero_perverseStalk_pullback_iff Λ j u M).mp
      ((smallEtaleStalkAb u.hom).map_isZero ((U V).map_isZero hz))
    exact (IsOpenImmersion.lift_fac j s.hom hr) ▸ z
  · intro h
    let T := smallEtaleSupport ((U X).obj M)
    have : SpectralSpace X := Scheme.spectralSpace_of_compactSpace_quasiSeparatedSpace X
    have hn : genericPoint X ∉ T := by
      rintro ⟨s,hs,live⟩
      exact live (h s hs)
    have hn' := Topology.notMem_closure_of_mem_genericPoints_of_isConstructible
      (mem_genericPoints_of_isGenericPoint_univ (genericPoint_spec X)) (constructibleModule_smallSupport Λ M hc) hn
    let V : X.Opens := ⟨(closure T)ᶜ,isClosed_closure.isOpen_compl⟩
    refine ⟨V.toScheme,V.ι,inferInstance,⟨⟨_,hn'⟩⟩,?_⟩
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (U V.toScheme).map_injective
    apply IsZero.eq_of_src
    apply isZero_of_forall_isZero_smallEtaleStalkAb
    intro s
    apply (isZero_perverseStalk_pullback_iff Λ V.ι s M).mpr
    by_contra live
    exact (s.hom default).property (subset_closure (show (V.ι (s.hom default)) ∈ T from
      ⟨s.map V.ι,rfl,live⟩))

variable (k : Type) [Field k]
local notation "V" => Spec (.of (MvPolynomial (Fin 1) k))
local notation "π" => fourierVectorBase k 1
local notation "H" t:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ (V)) t

/-- The positive transcendence degree locus on the coordinate line is its generic point. -/
theorem line_one_le_residueTrdeg_iff (x : (V)) :
    1 ≤ residueTrdeg k (π) x ↔ x = genericPoint (V) := by
  have : LocallyOfFiniteType (π) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  constructor
  · intro h
    by_contra ne
    have lt := trdeg_residueField_lt_of_specialization k (V) (π) (genericPoint_specializes x) (Ne.symm ne)
    exact (not_lt_of_ge h) (lt.trans_le (vectorResidueTrdeg_le k 1 _))
  · rintro rfl
    by_contra notpos
    have z : residueTrdeg k (π) (genericPoint (V)) = 0 := Cardinal.lt_one_iff.mp (lt_of_not_ge notpos)
    have dim := topologicalKrullDim_eq_trdeg_residueField k (V) (π) _ (genericPoint_spec (V))
    change topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin 1) k)) = ↑(Cardinal.toENat (residueTrdeg k (π) _)) at dim
    rw [z] at dim
    simp [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field] at dim

/-- On the line, the ordinary top cohomology of an upper-perverse complex has punctual support,
and this single punctuality condition plus ordinary boundedness suffices. -/
theorem vectorUpperCondition_line_iff [Finite Λ] (K : (vectorBoundedConstructible k 1 Λ).FullSubcategory) (t : ℤ) :
    vectorUpperCondition k 1 Λ t K ↔ K.obj.IsLE t ∧ IsPunctualEtaleModule Λ ((H t).obj K.obj) := by
  have co := K.property.2 t
  rw [punctual_iff_genericStalks Λ ((H t).obj K.obj) co]
  constructor
  · intro h
    refine ⟨vectorUpperCondition_isLE k 1 Λ K t h,fun s hs ↦ ?_⟩
    exact h t s 1 ((line_one_le_residueTrdeg_iff k _).mpr hs) (by omega)
  · rintro ⟨le,pt⟩ i s n hn high
    have b : n ≤ 1 := by exact_mod_cast hn.trans (vectorResidueTrdeg_le k 1 _)
    by_cases h : t < i
    · exact (smallEtaleStalkAb s.hom).map_isZero ((U (V)).map_isZero
        (DerivedCategory.Plus.isZero_homology_of_isLE K.obj t i h))
    obtain rfl : n = 1 := by omega
    obtain rfl : i = t := by omega
    exact pt s ((line_one_le_residueTrdeg_iff k _).mp hn)

end DimensionGrowth.Fourier
