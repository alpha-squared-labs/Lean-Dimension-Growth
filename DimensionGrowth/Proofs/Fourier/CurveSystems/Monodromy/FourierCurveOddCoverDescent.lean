/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurvePermutationComponents
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteEtaleRankSheets
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Finrank

/-! Restriction followed by the finite-cover trace on arbitrary abelian
coefficients. For a mod-two sheaf an odd number of sheets gives a
retraction, including after lifting coefficients in the affine-line test. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth
open EtaleCompactSections EtaleSiteComparison
open scoped EtaleCompactSections.BoundaryCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
local notation "Ab₁" => AddCommGrpCat.{1}

section Trace
variable {S : Scheme.{0}} (V : S.Etale) {T : S.Etale} {I : Type} [Fintype I]
  (sheet : I → (T ⟶ V)) (surj : Function.Surjective T.hom) (enum : enumeratesCoverSheets V sheet)
  (F : Sheaf S.smallEtaleTopology Ab)

/-- On all coefficients the unit followed by the trace is multiplication by the degree. -/
theorem fourierFiniteCover_unit_trace :
    (coverRestrictionAdjunction Ab V).unit.app F ≫ finiteCoverTrace V sheet surj enum F =
      Fintype.card I • 𝟙 F := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  apply AddCommGrpCat.hom_ext
  ext x : 1
  apply coverSections_ext surj F
  intro Z a t
  change F.obj.map a.op (finiteCoverTraceSection V sheet surj enum F W.unop
    (F.obj.map (prod.snd : V ⨯ W.unop ⟶ W.unop).op x)) = F.obj.map a.op (Fintype.card I • x)
  rw [finiteCoverTraceSection_restrict V sheet surj enum F a t, map_nsmul]
  simp only [← Functor.map_comp_apply, ← op_comp, prod.lift_snd, Finset.sum_const,
    Finset.card_univ]

/-- Odd-degree finite étale descent for a sheaf annihilated by two.
The sheets need only be numbered after a surjective étale base change. -/
def fourierFiniteCover_oddRetract (odd : Odd (Fintype.card I)) (ann : 2 • 𝟙 F = 0) :
    Retract F ((coverDirectImage Ab V).obj (F.over V)) where
  i := (coverRestrictionAdjunction Ab V).unit.app F
  r := finiteCoverTrace V sheet surj enum F
  retract := by
    rw [fourierFiniteCover_unit_trace V sheet surj enum F]
    obtain ⟨n,hn⟩ := odd
    rw [hn, add_nsmul, mul_nsmul, ann, nsmul_zero, one_nsmul, zero_add]

end Trace

attribute [local instance] ArtinSchreierTwist.sliceDense ArtinSchreierTwist.sliceSheafify

/-- On the covering site a step of the mod-two filtration has constant quotient of rank one. -/
def FourierCoverBinaryStep {S : Scheme.{0}} (G : Sheaf S.smallEtaleTopology Ab) (V : S.Etale) :
    SetRel (Subobject (G.over V)) (Subobject (G.over V)) :=
  {p | ∃ le : p.1 ≤ p.2, Nonempty (cokernel (p.1.ofLE p.2 le) ≅
    (underlyingAbelian ((constantSheaf S.smallEtaleTopology (ModuleCat.{0} (ZMod 2))).obj
      (ModuleCat.of (ZMod 2) (ZMod 2)))).over V)}

section Upstairs
local notation "Λ₂" => ZMod 2

/-- An odd finite étale cover with a unipotent mod-two pullback suffices.
The original sheaf on the whole line may have arbitrary boundary stalks. -/
theorem fourierAffineLine_unipotentOnOddCover {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    (D : Polynomial K) (nz : D ≠ 0)
    (F : Sheaf (Spec (.of (Polynomial K))).smallEtaleTopology Ab₁)
    (G : Sheaf (parameterOpen D).smallEtaleTopology Ab) (ann : 2 • 𝟙 G = 0)
    (V : (parameterOpen D).Etale) [IsFinite V.hom]
    (degree : ℕ) (rank : Stacks.Morphisms.IsFiniteLocallyFreeOfRank V.hom degree) (odd : Odd degree)
    (s : RelSeries (FourierCoverBinaryStep G V))
    (head : IsZero (Subobject.underlying.obj s.head)) (last : IsIso s.last.arrow) (d : ℕ)
    (e : (Stacks.EtaleCohomology.etaleRestriction.{0,0} (parameterInclusion D)).obj F ≅
      (sheafCompose (parameterOpen D).smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}).obj G) :
    Subsingleton (Sheaf.H.{1} F (d+2)) := by
  have : Nontrivial (Localization.Away D) := (Localization.Away.isDomain nz).toNontrivial
  have : Etale V.hom := V.prop
  obtain ⟨T, _, surj, sheet, enum⟩ := fourierFiniteEtale_rankSheets V degree
    ((Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq V.hom degree).mp rank)
  have oddSheets : Odd (Fintype.card (Fin degree)) := (Fintype.card_fin degree).symm ▸ odd
  let L := sheafCompose (parameterOpen D).smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}
  let E := Stacks.EtaleCohomology.extensionByZero.{0,0} (parameterInclusion D)
  let P := coverDirectImage Ab V
  have : PreservesLimitsOfSize.{0,0} P := (coverRestrictionAdjunction Ab V).rightAdjoint_preservesLimits
  have : PreservesFiniteColimits P := coverDirectImage_preservesFiniteColimits V sheet surj enum
  have : (parameterOpen D).smallEtaleTopology.PreservesSheafification AddCommGrpCat.uliftFunctor.{1,0} := (smallEtaleCoefficientLiftProperties (parameterOpen D)).1
  have : PreservesFiniteLimits L := Stacks.Cohomology.CoefficientLift.uliftSheafCompose_preservesFiniteLimits.{0,1} _
  have : PreservesFiniteColimits L := Stacks.Cohomology.CoefficientLift.uliftSheafCompose_preservesFiniteColimits.{0,1} _
  have := Stacks.EtaleCohomology.extensionByZero_exact.{0,0} (parameterInclusion D)
  let A := P ⋙ L ⋙ E
  let H := Sheaf.functorH.{1,1,0,1} (Spec (.of (Polynomial K))).smallEtaleTopology (d+2)
  have filtered := fourierRelSeries_cohomology A s (d+2) (fun step ↦ by
    obtain ⟨le,⟨iso⟩⟩ := step
    let fgt := sheafCompose (parameterOpen D).smallEtaleTopology (forget₂ (ModuleCat.{0} Λ₂) Ab)
    let cmp := P.mapIso iso ≪≫ fgt.mapIso (permutationDirectImageIso Λ₂ V surj sheet enum).symm
    have van := fourierAffineLine_finiteCoverPermutationHigher D nz V 1 d
    let hcmp := ((L ⋙ E ⋙ H).mapIso cmp).addCommGroupIsoToAddEquiv
    exact ⟨le, ⟨fun x y ↦ hcmp.injective (van.elim _ _)⟩⟩) head
  let r := (fourierFiniteCover_oddRetract V sheet surj enum G oddSheets ann).map (L ⋙ E ⋙ H)
  let incl := (AddCommGrpCat.mono_iff_injective r.i).mp (mono_of_mono_fac r.retract)
  let endIso := ((A ⋙ H).mapIso (asIso s.last.arrow)).addCommGroupIsoToAddEquiv
  let onOpen := ((E ⋙ H).mapIso e).addCommGroupIsoToAddEquiv
  let counit := (AddEquiv.ofBijective _ (fourierAffineLine_principalCounit D nz F d)).symm
  exact ⟨fun x y ↦ counit.injective (onOpen.injective (incl (endIso.symm.injective (filtered.elim _ _))))⟩
end Upstairs

end DimensionGrowth
