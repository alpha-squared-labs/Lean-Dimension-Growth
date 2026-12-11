/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveModelCohomology
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveInteriorExcision
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleProductCompactificationCohomology

/-! Excision and finite modification for disjoint smooth branches on a
possibly reducible curve. The compactification of the original curve is arbitrary. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {I : Type} [Finite I] {U X : I → Scheme.{0}} (i : ∀ a, U a ⟶ X a)
    [∀ a, IsOpenImmersion (i a)]
local notation "incl" => Sigma.desc (fun a ↦ i a ≫ Sigma.ι X a)

omit [Finite I] in
theorem branchCoproduct_open : IsOpenImmersion incl := by
  apply isOpenImmersion_sigmaDesc
  intro a b ne
  apply Set.disjoint_left.mpr
  rintro _ ⟨y,rfl⟩ ⟨z,eq⟩
  exact ne ((IntegralEtaleComponentFamily.range_sigma_inclusion X b a (i a y)).mp ⟨i b z,eq⟩)

omit [Finite I] [∀ a, IsOpenImmersion (i a)] in
theorem branchCoproduct_dominant [∀ a, IsDominant (i a)] : IsDominant incl := by
  constructor
  intro z
  obtain ⟨⟨a,x⟩,rfl⟩ := (sigmaMk X).surjective z
  rw [sigmaMk_mk]
  apply closure_mono (s := (Sigma.ι X a) '' Set.range (i a))
  · rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨Sigma.ι U a y, congrArg (fun t : U a ⟶ ∐ X ↦ t y) (Sigma.ι_comp_desc ..)⟩
  · exact mem_closure_image (Sigma.ι X a).continuous.continuousAt ((i a).denseRange x)

omit [Finite I] [∀ a, IsOpenImmersion (i a)] in
theorem branchCoproduct_cartesian (a : I) :
    IsPullback (Sigma.ι U a) (i a) incl (Sigma.ι X a) := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback _ _ _ _ (Sigma.ι_comp_desc ..)
  ext t
  obtain ⟨⟨b,x⟩,rfl⟩ := (sigmaMk U).surjective t
  rw [sigmaMk_mk]
  have fac := congrArg (fun g : U b ⟶ ∐ X ↦ g x) (Sigma.ι_comp_desc (fun a ↦ i a ≫ Sigma.ι X a) b)
  change incl (Sigma.ι U b x) ∈ Set.range (Sigma.ι X a) ↔ Sigma.ι U b x ∈ Set.range (Sigma.ι U a)
  rw [show incl (Sigma.ι U b x) = Sigma.ι X b (i b x) from fac]
  exact (IntegralEtaleComponentFamily.range_sigma_inclusion X a b _).trans
    (IntegralEtaleComponentFamily.range_sigma_inclusion U a b x).symm

variable {V Y : Scheme.{0}} (v : ∀ a, U a ⟶ V) [∀ a, IsOpenImmersion (v a)]
    (disj : Pairwise fun a b ↦ Disjoint (Set.range (v a)) (Set.range (v b)))
    (small : (⋃ a, Set.range (v a))ᶜ.Finite)
    (j : V ⟶ Y) [IsOpenImmersion j] {K : Type} [Field K] [IsAlgClosed K]
    (p : Y ⟶ Spec (.of K)) [IsProper p]
local notation "o" => Sigma.desc v

include disj small in
/-- Glue the cofinite branch computations without any smoothness,
normality or irreducibility condition on the original curve. -/
def cofiniteBranch_compactCohomology [∀ a, IsDominant (i a)] (h : ∀ a, X a ⟶ Y)
    [∀ a, IsFinite (h a)] (agree : ∀ a, i a ≫ h a = v a ≫ j)
    {R : Type} [CommRing R] (F : Sheaf V.smallEtaleTopology (ModuleCat.{0} R)) (d : ℕ) :
    compactCohomology j F (d+2) ≃+
      ∀ a, compactCohomology (i a) ((arithmeticPullback (v a) (ModuleCat.{0} R)).obj F) (d+2) := by
  have : IsOpenImmersion o := isOpenImmersion_sigmaDesc U v disj
  have : IsOpenImmersion incl := branchCoproduct_open i
  have : IsDominant incl := branchCoproduct_dominant i
  have : IsFinite (Sigma.desc h) := finiteCoproductMorphism (fun a ↦ ‹∀ a, IsFinite (h a)› a)
  have : Finite {x : V // x ∉ Set.range o} := by
    change Finite ↥(Set.range o)ᶜ
    apply Set.Finite.to_subtype
    apply small.subset
    intro x hx mem
    obtain ⟨a,y,rfl⟩ := Set.mem_iUnion.mp mem
    exact hx ⟨Sigma.ι U a y,congrArg (fun t : U a ⟶ V ↦ t y) (Sigma.ι_comp_desc ..)⟩
  have fac : incl ≫ Sigma.desc h = o ≫ j := by
    apply Sigma.hom_ext
    intro a
    simp only [Sigma.ι_comp_desc_assoc,Category.assoc,Sigma.ι_comp_desc,agree]
  let cmp := sharedOpen_compactCohomology (R := R) incl (o ≫ j) (Sigma.desc h)
    (sharedOpen_isPullback incl (o ≫ j) (Sigma.desc h) fac)
  let G := (arithmeticPullback o (ModuleCat.{0} R)).obj F
  let split := disjointOpenCompactCohomology (fun a ↦ Sigma.ι X a)
    (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ((sigmaOpenCover X).exists_eq x))
    (fun a b ne ↦ Opens.coe_disjoint.mpr (disjoint_opensRange_sigmaι X a b ne))
    incl (fun a ↦ Sigma.ι U a) i (branchCoproduct_cartesian i) G (d+2)
  refine (compactCohomology_cofiniteInterior o j p F d).trans ((cmp G (d+2)).trans (split.trans
    (AddEquiv.piCongrRight fun a ↦ ?_)))
  let e := ((arithmeticPullbackComp (ModuleCat.{0} R) (Sigma.ι U a) o).symm.app F) ≪≫
    eqToIso (congrArg (fun g : U a ⟶ V ↦ (arithmeticPullback g (ModuleCat.{0} R)).obj F) (Sigma.ι_comp_desc ..))
  let H := extensionByZero (i a) R ⋙ sheafCompose (X a).smallEtaleTopology
    (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} _ (d+2)
  exact (H.mapIso e).addCommGroupIsoToAddEquiv

include disj small in
/-- The schematic closures provide all the required finite maps, including
when several branches meet at a singular point of the original model. -/
def compactCohomology_branchClosures [∀ a, QuasiCompact (v a ≫ j)]
    {R : Type} [CommRing R] (F : Sheaf V.smallEtaleTopology (ModuleCat.{0} R)) (d : ℕ) :
    compactCohomology j F (d+2) ≃+
      ∀ a, compactCohomology (v a ≫ j).toImage ((arithmeticPullback (v a) (ModuleCat.{0} R)).obj F) (d+2) :=
  cofiniteBranch_compactCohomology (i := fun a ↦ (v a ≫ j).toImage) (v := v) (disj := disj)
    (small := small) (j := j) (p := p) (fun a ↦ (v a ≫ j).imageι) (fun a ↦ (v a ≫ j).toImage_imageι) F d

end DimensionGrowth.EtaleCompactSections
