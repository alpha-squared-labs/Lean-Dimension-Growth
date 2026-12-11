/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonCellRestriction
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonCoordinateFlag
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic

/-! Finite étale cohomology along the standard coordinate flag. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open DimensionGrowth.EtaleCompactSections
open Stacks.AlgebraicGeometry.ProjPolyChart Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections CategoryTheory.Abelian
namespace DimensionGrowth.Marmon
attribute [local instance] MvPolynomial.gradedAlgebra HasDerivedCategory.standard complementBinaryHasSheafify complementBinaryHasExt
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]

/-- The standard affine chart opposite the coordinate hyperplane as an
open immersion over the coefficient field, with its exact image. -/
def coordinateCell (n : ℕ) :
    { j : Spec (.of (Poly K (n+1))) ⟶ AlgebraicGeometry.Proj (polyGrading K (n+1)) //
      IsOpenImmersion j ∧ j ≫ projToSpecCoeff K (n+1) = Spec.map (CommRingCat.ofHom MvPolynomial.C) ∧
        Set.range j.base = (Set.range (coordinateHyperplane K n).base)ᶜ } := by
  let p := projToSpecCoeff K (n+1)
  let x := (0 : Fin (n+2))
  let e := (MvPolynomial.renameEquiv K (finSuccAboveEquiv x)).toRingEquiv.trans (chartEquiv K (n+1) x)
  let b := CommRingCat.ofHom e.symm.toRingHom
  have : IsIso b := (ConcreteCategory.isIso_iff_bijective b).mpr e.symm.bijective
  let s := Spec.map b
  let j := Proj.awayι (polyGrading K (n+1)) (MvPolynomial.X x) (X_mem_one K (n+1) x) Nat.one_pos
  let pi := Spec.map (CommRingCat.ofHom (MvPolynomial.C : K →+* Poly K (n+1)))
  have overBase : (s ≫ j) ≫ p = pi := by
    rw [Category.assoc, show j ≫ p = _ from Stacks.AlgebraicGeometry.ProjBaseChange.awayι_comp_projToSpecCoeff K (n+1) x]
    dsimp only [s, pi]
    rw [← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c ↦ ?_))
    change e.symm (coeffToAway K (n+1) x c) = MvPolynomial.C c
    apply e.injective
    simp [e]
  refine ⟨s ≫ j, inferInstance, overBase, ?_⟩
  change Set.range (fun z ↦ j (s z)) = (Set.range (coordinateHyperplane K n))ᶜ
  have onto : Function.Surjective s := Scheme.Hom.surjective s
  rw [show Set.range (fun z ↦ j (s z)) = Set.range j from onto.range_comp j]
  ext z
  change z ∈ j.opensRange ↔ _
  dsimp only [j]
  rw [Proj.opensRange_awayι]
  simp only [Set.mem_compl_iff, Proj.mem_basicOpen]
  exact (coordinateHyperplane_range K n z).not.symm

/-- The coordinate restriction is injective through degree 2n+1 and
surjective through degree 2n. -/
theorem coordinateHyperplane_comparison (n i a : ℕ) (low : i ≤ 2*n+1) :
    let f := constantExtRestriction (ZMod (2^(a+1))) (coordinateHyperplane K n) i
    Function.Injective f ∧ (i ≤ 2*n → Function.Surjective f) := by
  let j := (coordinateCell K n).val
  have : IsOpenImmersion j := (coordinateCell K n).property.1
  have : IsProper (projToSpecCoeff K (n+1)) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff K (n+1)
  let C := TauCeti.Compactification.ofHom j (projToSpecCoeff K (n+1)) (coordinateCell K n).property.2.1
  have h := affineCell_boundaryComparison K (n+1) C (coordinateHyperplane K n)
    (coordinateCell K n).property.2.2 i a (by omega)
  exact ⟨h.1, fun hi ↦ h.2 (by omega)⟩

local notation "space" n:arg => AlgebraicGeometry.Proj (homogeneousSubmodule (Fin (n+1)) K)
local notation "line" n:arg a:arg => constantModuleSheaf (ZMod (2^(a+1))) (Scheme.smallEtaleTopology (space n))

theorem projectiveSpace_constantExt_above (n a i : ℕ) (high : 2*n < i) :
    Subsingleton (Ext (line n a) (line n a) i) := by
  let p := projToSpecCoeff K n
  have : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff K n
  have : CompactSpace (space n) := QuasiCompact.compactSpace_of_compactSpace p
  have : QuasiSeparatedSpace (space n) := quasiSeparatedSpace_of_quasiSeparated p
  have dim : topologicalKrullDim (space n) ≤ n := by
    simpa using Stacks.ProjectiveSpace.topologicalKrullDim_le K (Fin (n+1))
  let m := 2^(a+1)
  let F := projectiveConstantCoefficient (space n) m
  have ann : m • 𝟙 (AddCommGrpCat.of (ZMod m)) = 0 := by
    ext x
    change m • x = 0
    simp [nsmul_eq_mul]
  let C := AddCommGrpCat.uliftFunctor.{1,0} ⋙ constantSheaf (Scheme.smallEtaleTopology (space n)) AddCommGrpCat.{1}
  have van : Subsingleton (Sheaf.H.{1} F i) :=
    fourierGeometricQcqsVanishing n p dim (a+1) F (coefficientAnnihilator_map C ann) i (by omega)
  exact (finiteConstantRestrictionSquare (𝟙 (space n)) m i).choose.toEquiv.subsingleton_congr.mpr van

/-- Odd constant cohomology vanishes at every positive binary precision on
projective space. At the end of the flag only injectivity is needed. -/
theorem projectiveSpace_oddConstantExt (n a i : ℕ) (odd : i % 2 = 1) :
    Subsingleton (Ext (line n a) (line n a) i) := by
  induction n with
  | zero => exact projectiveSpace_constantExt_above K 0 a i (by omega)
  | succ n ih =>
    by_cases high : 2*(n+1) < i
    · exact projectiveSpace_constantExt_above K (n+1) a i high
    · exact (coordinateHyperplane_comparison K n i a (by omega)).1.subsingleton

end DimensionGrowth.Marmon
