/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerversePointComparison
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.SmoothStratumOfClosed
import StacksFrontier.AlgebraicGeometry.Variety.ImageDimension
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel

/-! Smooth locally closed strata realizing a prescribed point and a finite family of sheaves. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [PerfectField k] (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "I" j:arg => etaleModuleInverseImage.{0,0} Λ j

/-- Every scheme point of affine space is the generic point of a smooth integral locally
closed stratum on which a prescribed finite family of constructible modules is lisse.
The residue transcendence degree at the point bounds the stratum dimension from below. -/
theorem vectorPoint_smoothStratum {ι : Type} [Finite ι] (x : (V))
    (A : ι → EtaleModules.{0,0} Λ (V)) (cons : ∀ i, IsConstructibleEtaleModule Λ (A i)) :
    ∃ (W : Scheme.{0}) (_ : IsIntegral W) (_ : IsNoetherian W) (j : W ⟶ (V)) (_ : IsImmersion j) (e : ℕ),
      SmoothOfRelativeDimension e (j ≫ fourierVectorBase k m) ∧ j (genericPoint W) = x ∧
      residueTrdeg k (fourierVectorBase k m) x ≤ (e : Cardinal) ∧
      ∀ i, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ W.smallEtaleTopology ((I j).obj (A i)) := by
  classical
  let p := fourierVectorBase k m
  have : LocallyOfFiniteType p := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨U,T,b,cb,e,smooth,ne,irr,range⟩ :=
    exists_smoothOfRelativeDimension_closedImmersion_of_isClosed p (closure {x}) isClosed_closure
      ⟨x,subset_closure (Set.mem_singleton x)⟩
  let v := b ≫ U.ι
  have : SmoothOfRelativeDimension e (v ≫ p) := by simpa only [v,Category.assoc] using smooth
  have : Smooth (v ≫ p) := SmoothOfRelativeDimension.smooth e _
  have : IsReduced T := (v ≫ p).isReduced_of_smooth
  have : IsIntegral T := isIntegral_of_irreducibleSpace_of_isReduced T
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (v ≫ p)
  have : TopologicalSpace.NoetherianSpace T := v.isEmbedding.isInducing.noetherianSpace
  have : IsNoetherian T := ⟨⟩
  have inside (t : T) : v t ∈ closure {x} ∩ (U : Set (V)) := range ▸ Set.mem_range_self (f := v.base) t
  have xU : x ∈ U := (specializes_iff_mem_closure.mpr (inside ne.some).1).mem_open U.isOpen (inside ne.some).2
  have hit : x ∈ Set.range v.base := range ▸ ⟨subset_closure (Set.mem_singleton x),xU⟩
  obtain ⟨t,ht⟩ := hit
  have gen : v (genericPoint T) = x := by
    apply Inseparable.eq
    apply Specializes.antisymm
    · exact ht ▸ (genericPoint_specializes t).map v.continuous
    · exact specializes_iff_mem_closure.mpr (inside (genericPoint T)).1
  have loc (i : ι) := isConstructibleEtaleModule_etaleModuleInverseImage Λ v (A i) (cons i)
  choose B nb lisse _ using fun i ↦ exists_opens_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule Λ (loc i) (loc i)
  let W := ⨅ i, B i
  have genW : genericPoint T ∈ W := by
    change genericPoint T ∈ ((⨅ i, B i : T.Opens) : Set T)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr fun i ↦ ((genericPoint_spec T).mem_open_set_iff (B i).isOpen).mpr (by simpa using nb i)
  have : Nonempty W.toScheme := ⟨⟨_,genW⟩⟩
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  have : IsLocallyNoetherian W.toScheme := LocallyOfFiniteType.isLocallyNoetherian W.ι
  have : CompactSpace W.toScheme := isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have : IsNoetherian W.toScheme := ⟨⟩
  let j := W.ι ≫ v
  have q : SmoothOfRelativeDimension e (j ≫ p) := by
    simpa only [j,Category.assoc] using SmoothOfRelativeDimension.etale_comp e W.ι (v ≫ p)
  have : Smooth (j ≫ p) := SmoothOfRelativeDimension.smooth e _
  have hx : j (genericPoint W.toScheme) = x := by
    change v (W.ι (genericPoint W.toScheme)) = x
    rwa [genericPoint_eq_of_isOpenImmersion W.ι]
  refine ⟨W.toScheme,inferInstance,inferInstance,j,inferInstance,e,q,hx,?_,fun i ↦ ?_⟩
  · rw [←hx]
    apply (trdeg_residueField_map_le k j (j ≫ p) p rfl (genericPoint W.toScheme)).trans
    have bound : topologicalKrullDim (closure ({genericPoint W.toScheme} : Set W.toScheme)) ≤ e :=
      Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans_eq
        (topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field e (j ≫ p))
    rw [topologicalKrullDim_closure_singleton_eq_trdeg k W.toScheme (j ≫ p) _] at bound
    exact Cardinal.toENat_le_natCast.mp (WithBot.coe_le_coe.mp bound)
  · have sub : Set.range W.ι.base ⊆ Set.range (B i).ι.base := by
      rw [W.range_ι,(B i).range_ι]
      exact iInf_le B i
    exact Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_congr _ Λ ((etaleModuleInverseImageCompIso.{0,0} Λ W.ι v).app (A i)).symm
      (isFiniteTypeLocallyConstant_inverseImage_opensι_of_subset Λ (B i).ι (lisse i) W sub)
end DimensionGrowth.Fourier
