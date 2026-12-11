/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonAmbientFlagTate
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveTopCell
public import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural

/-! The ambient polynomial model and its Frobenius on the arithmetic
base change of projective space. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MvPolynomial
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections Stacks.Frobenius
open Stacks.AlgebraicGeometry.ProjPolyChart Stacks.ProjectiveCohomology
namespace DimensionGrowth.Marmon
open EtaleSiteComparison
attribute [local instance] HasDerivedCategory.standard MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] (n : ℕ)
local notation "K" => Alg k
local notation "π" => projModelMap n (algebraMap k (K))
local notation "b" => projToSpecCoeff (K) n
local notation "f" => projToSpecCoeff k n
local notation "σq" => FiniteField.frobeniusAlgEquivOfAlgebraic k (K)

omit [Fintype k] in
theorem ambientFieldSquare :
    IsPullback (π) (b) (f) (specAlgebraMap k (K)) := by
  rw [projToSpecCoeff_eq_projModelToSpec, projToSpecCoeff_eq_projModelToSpec]
  exact (isPullback_projModelToSpec k (K) n (algebraMap k (K))).flip

local notation "sq" => ambientFieldSquare (k := k) n
omit [Fintype k] in
private theorem ambientConjugation_baseChange (σ : (K) ≃ₐ[k] (K)) :
    ambientConjugation (n := n+1) σ = baseChangedConstantMap (sq) σ.symm := by
  have conjugate : ambientConjugation (n := n+1) σ = projModelMap n σ.symm.toRingHom := by
    unfold ambientConjugation projModelMap
    congr 1
  rw [conjugate]
  apply (sq).hom_ext
  · rw [baseChangedConstantMap, IsPullback.lift_fst, projModelMap_comp,
      show σ.symm.toRingHom.comp (algebraMap k (K)) = algebraMap k (K) from RingHom.ext σ.symm.commutes]
  · rw [baseChangedConstantMap, IsPullback.lift_snd, projToSpecCoeff_eq_projModelToSpec]
    exact projModelMap_comp_projModelToSpec n _

theorem ambientFrobenius_fieldSquare (p q : ℕ) [Fact p.Prime] [CharP k p]
    (card : Fintype.card k = p^q) :
    ambientGeometricFrobenius (k := k) n p q ≫ (sq).isoPullback.hom =
      (sq).isoPullback.hom ≫ geometricFrobeniusBaseChange (Over.mk (f)) (K) p q card := by
  have : CharP (K) p := charP_of_injective_algebraMap (algebraMap k (K)).injective p
  have h : ambientGeometricFrobenius (k := k) n p q = baseChangedGeometricFrobenius (sq) p q card := by
    rw [ambientGeometricFrobenius, baseChangedGeometricFrobenius_eq (sq) p q card (σq) (fun _ ↦ rfl),
      ambientConjugation_baseChange]
  rw [h]
  apply pullback.hom_ext
  · rw [Category.assoc, (sq).isoPullback_hom_fst, Category.assoc]
    erw [geometricFrobeniusBaseChange_comp_fst, ← Category.assoc, (sq).isoPullback_hom_fst]
    exact (sq).lift_fst _ _ _
  · rw [Category.assoc, (sq).isoPullback_hom_snd, Category.assoc]
    erw [geometricFrobeniusBaseChange_comp_snd, (sq).isoPullback_hom_snd]
    exact (sq).lift_snd _ _ _

omit [Fintype k] in
/-- The all-zero point in a standard affine chart is a section over the
original field, including dimension zero. -/
theorem ambientProjectiveSection :
    ∃ s : Spec (.of k) ⟶ AlgebraicGeometry.Proj (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k n), s ≫ (f) = 𝟙 _ := by
  let x : Fin (n+1) := 0
  let j := Proj.awayι (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading k n) (MvPolynomial.X x) (X_mem_one k n x) Nat.one_pos
  let ev := (MvPolynomial.eval (R := k) (fun _ : {i : Fin (n+1) // i ≠ x} ↦ 0)).comp (chartEquiv k n x).symm.toRingHom
  refine ⟨Spec.map (CommRingCat.ofHom ev) ≫ j, ?_⟩
  rw [Category.assoc, show j ≫ (f) = _ from Stacks.AlgebraicGeometry.ProjBaseChange.awayι_comp_projToSpecCoeff k n x,
    ← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext c
  change MvPolynomial.eval _ ((chartEquiv k n x).symm (coeffToAway k n x c)) = c
  rw [← chartHom_C k n x c, ← chartEquiv_apply, RingEquiv.symm_apply_apply, MvPolynomial.eval_C]

end DimensionGrowth.Marmon
