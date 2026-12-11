/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveDisjointBranches

/-! Splitting the compact cohomology of a finite disjoint union into the
groups of its members, with every group computed in the same proper model. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {I K R : Type} [Finite I] [Field K] [IsAlgClosed K] [CommRing R]
    {U : I → Scheme.{0}} {V X : Scheme.{0}}
    (v : ∀ a, U a ⟶ V) [∀ a, IsOpenImmersion (v a)] [IsOpenImmersion (Sigma.desc v)]
    (j : V ⟶ X) [IsOpenImmersion j] (p : X ⟶ Spec (.of K)) [IsProper p]
local notation "M" => ModuleCat.{0} R

/-- There is no dimension assumption on the complement of the disjoint
union in the ambient space. Each factor is extended to the original common
model, and the sheaf is the restriction of the same sheaf on V. -/
def compactCohomology_commonModelBranches [∀ a, QuasiCompact (v a ≫ j)]
    (F : Sheaf V.smallEtaleTopology M) (q : ℕ) :
    compactCohomology (Sigma.desc v ≫ j) ((arithmeticPullback (Sigma.desc v) M).obj F) (q+2) ≃+
      ∀ a, compactCohomology (v a ≫ j) ((arithmeticPullback (v a) M).obj F) (q+2) := by
  let o := Sigma.desc v
  let G := (arithmeticPullback o M).obj F
  let s := fun a ↦ Sigma.ι U a
  have cover : ⋃ a, Set.range (s a) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ((sigmaOpenCover U).exists_eq x)
  have small : (⋃ a, Set.range (s a))ᶜ.Finite := by simp [cover]
  have disj : Pairwise fun a b ↦ Disjoint (Set.range (s a)) (Set.range (s b)) :=
    fun a b ne ↦ Opens.coe_disjoint.mpr (disjoint_opensRange_sigmaι U a b ne)
  let h := fun a ↦ v a ≫ j
  let i := fun a ↦ (h a).toImage
  have agree (a : I) : i a ≫ (h a).imageι = s a ≫ (o ≫ j) := by
    rw [(h a).toImage_imageι, ← Category.assoc, Sigma.ι_comp_desc]
  let split := cofiniteBranch_compactCohomology (i := i) (v := s) (disj := disj)
    (small := small) (j := o ≫ j) (p := p) (fun a ↦ (h a).imageι) agree G q
  apply split.trans (AddEquiv.piCongrRight fun a ↦ ?_)
  let cmp := sharedOpen_compactCohomology (i a) (h a) (h a).imageι
    (sharedOpen_isPullback _ _ _ (h a).toImage_imageι) ((arithmeticPullback (s a) M).obj G) (q+2)
  let e := ((arithmeticPullbackComp M (s a) o).symm.app F) ≪≫
    eqToIso (congrArg (fun f : U a ⟶ V ↦ (arithmeticPullback f M).obj F) (Sigma.ι_comp_desc v a))
  let H := extensionByZero (h a) R ⋙ sheafCompose X.smallEtaleTopology
    (forget₂ M AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0,0} X.smallEtaleTopology (q+2)
  exact cmp.symm.trans (H.mapIso e).addCommGroupIsoToAddEquiv

end DimensionGrowth.EtaleCompactSections
