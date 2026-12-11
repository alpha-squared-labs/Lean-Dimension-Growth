/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurveSupportDimension
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleSupportedCohomologyDimension
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveCompactificationBound

/-! The support argument of SGA 4 XIV with a fixed binary exponent.
Stacks 0F0N gives a filtered union of closed-support subobjects. Both
passage to these subobjects and restriction to their closed supports
preserve the original exponent. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections Stacks.EtaleCohomology
attribute [local instance high] Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology
attribute [local instance] HasExt.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R K : Type} [CommRing R] [Field K] [IsSepClosed K] [NeZero (2 : K)]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [IsSeparated f] [CompactSpace X]

omit [IsSepClosed K] [NeZero (2 : K)] [IsSeparated f] in
include f in
/-- For a module sheaf killed by N and supported in dimension at most r,
it suffices to bound abelian sheaves killed by that same N on schemes
of dimension at most r. The scalar ring of the original sheaf is arbitrary. -/
theorem supportedModuleExt_vanish_of_annihilatorBound
    (G : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (N r p : ℕ) (ann : N • 𝟙 G = 0)
    (supp : supportDimLE G r) (high : 2*r < p)
    (cd : ∀ (Z : Scheme.{0}) [CompactSpace Z] [QuasiSeparatedSpace Z] (g : Z ⟶ Spec (.of K))
      [LocallyOfFiniteType g], topologicalKrullDim Z ≤ r → FourierAnnihilatorBound Z N (2*r)) :
    Subsingleton (Abelian.Ext.{1}
      ((constantSheaf X.smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R)) G p) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := {}
  let L := sheafCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}
  let F := L.obj (underlyingAbelian G)
  have annF : N • 𝟙 F = 0 := coefficientAnnihilator_map L
    (coefficientAnnihilator_map (sheafCompose X.smallEtaleTopology
      (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})) ann)
  let E := Scheme.trdegLESet K f r
  have incl : smallEtaleSupport F ⊆ E := fun {x} hx ↦ trdeg_le_of_mem_liftedSupport f G r supp x hx
  obtain ⟨I, _, _, D, ι, ⟨hc⟩, mono, closed⟩ :=
    exists_isFilteredColimit_isClosed_support_smallEtale E (Scheme.stableUnderSpecialization_trdegLESet K f r)
      F ((smallEtaleSupport_subset_iff F E).mp incl)
  suffices Subsingleton (Sheaf.H.{1} F p) from
    (constantModuleExt_liftedCohomology X G p).injective.subsingleton
  apply subsingleton_sheafH_of_isColimit hc p
  intro t
  obtain ⟨W, hW, sub, outside⟩ := closed t
  let J := Scheme.IdealSheafData.vanishingIdeal (⟨W,hW⟩ : TopologicalSpace.Closeds X)
  let i := J.subschemeι
  have image : Set.range i = W := by
    rw [Scheme.IdealSheafData.range_subschemeι,Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have : IsIso ((smallEtaleAdjunctionAb i).unit.app (D.obj t)) :=
    isIso_smallEtaleAdjunctionAb_unit_app_of_isZero_stalk i _ (fun s hs ↦ outside s (by rwa [image] at hs))
  have : CompactSpace J.subscheme := (IsClosedImmersion.isClosedEmbedding i).compactSpace
  have : IsLocallyNoetherian J.subscheme := LocallyOfFiniteType.isLocallyNoetherian (i ≫ f)
  have : IsNoetherian J.subscheme := {}
  have dim : topologicalKrullDim J.subscheme ≤ r := by
    rw [topologicalKrullDim_eq_iSup_trdeg_residueField K J.subscheme (i ≫ f)]
    refine iSup_le fun z ↦ ?_
    have hz : i z.val ∈ E := sub (image ▸ ⟨z.val,rfl⟩)
    simp only [E, Scheme.trdegLESet, Set.mem_ofPred_eq] at hz
    rw [trdeg_residueField_of_surjectiveOnStalks K f i z.val] at hz
    exact_mod_cast Cardinal.toENat_le_natCast.2 hz
  have : Mono (ι.app t) := mono t
  have annD : N • 𝟙 (D.obj t) = 0 := by
    let v : D.obj t ⟶ F := ι.app t
    have : Mono v := mono t
    apply (cancel_mono v).mp
    rw [Preadditive.nsmul_comp,Category.id_comp,zero_comp]
    simpa only [Preadditive.comp_nsmul,Category.comp_id,comp_zero] using congrArg (v ≫ ·) annF
  have : (smallEtalePullbackAb i).Additive := (smallEtaleAdjunctionAb i).left_adjoint_additive
  let H := (smallEtalePullbackAb i).obj (D.obj t)
  have hH := cd J.subscheme (i ≫ f) dim H
    (coefficientAnnihilator_map (smallEtalePullbackAb i) annD) p high
  have push := (Equiv.ofBijective _ (etaleCohomologyDirectImageMap_bijective.{0,0,1} i H p)).subsingleton_congr.2 hH
  have zero := (Stacks.Cohomology.GlobalSections.subsingleton_sheafH_iff_isZero_rightDerivedΓ.{0} _ _ _).mp push
  apply (Stacks.Cohomology.GlobalSections.subsingleton_sheafH_iff_isZero_rightDerivedΓ.{0} _ _ _).mpr
  exact zero.of_iso (((Sheaf.Γ X.smallEtaleTopology AddCommGrpCat.{1}).rightDerived p).mapIso
    (asIso ((smallEtaleAdjunctionAb i).unit.app (D.obj t))))

include f in
/-- On an arbitrary-dimensional separated finite-type scheme the Ext of a
binary-power module sheaf supported in dimension r ≤ 1 vanishes above 2r.
The scalar ring of the module itself can have characteristic zero. -/
theorem supportedModuleExt_vanish_of_binaryCurve
    (G : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (a r p : ℕ) (ann : 2^a • 𝟙 G = 0)
    (small : r ≤ 1) (supp : supportDimLE G r) (high : 2*r < p) :
    Subsingleton (Abelian.Ext.{1}
      ((constantSheaf X.smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R)) G p) := by
  interval_cases r
  · apply supportedModuleExt_vanish_of_separatedBound f G (2^a) (by positivity) ann 0 p supp high
    intro Z h _ _ _ dim
    exact finiteTypeDimensionZero_bound h (by simpa using dim)
  apply supportedModuleExt_vanish_of_annihilatorBound f G (2^a) 1 p ann supp high
  intro Z _ _ h _ dim
  exact fourierSeparableCurve_binaryPowerBound h dim a

end DimensionGrowth.EtaleNearbyCycles
