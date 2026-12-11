/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveDeckGenusRanks
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveTateFibre
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBinaryJacobianDeck

/-! Deck multiplicities on the scalar extension of the project's geometric
mod-two cohomology, with compact support when the boundary has at most one point. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.Curves Module
open CurveGraph Stacks.AbelianGroup TensorProduct
open scoped TensorProduct
namespace DimensionGrowth.Fourier
open EtaleCompactSections
set_option quotPrecheck false
private theorem intertwinedRank {S V W : Type*} [Field S] [AddCommGroup V] [AddCommGroup W]
    [Module S V] [Module S W] (e : V ≃ₗ[S] W) (F : Module.End S V) (G : Module.End S W)
    (commutes : ∀ v, e (F v) = G (e v)) (x : S) :
    finrank S (F.eigenspace x) = finrank S (G.eigenspace x) := by
  exact (e.ofSubmodules _ _ (by
    ext w
    rw [Submodule.mem_map_equiv,Module.End.mem_eigenspace_iff,Module.End.mem_eigenspace_iff,
      ←e.injective.eq_iff,commutes,e.map_smul,e.apply_symm_apply])).finrank_eq

variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] {C : Scheme.{0}}
    (f : C ⟶ Spec (.of K)) [IsCurve K f] [Smooth f] [IsProper f] (dim : topologicalKrullDim C ≤ 1)
    (b : C ≅ C) (w : b.hom ≫ f = f)
variable {S : Type} [Field S] [Finite S] [CharP S 2]
local notation "B" => ZMod 2
local instance : Algebra ℤ_[2] (B) := (PadicInt.toZModPow (p:=2) 1).toAlgebra
local instance : Algebra (B) S := (ZMod.castHom (by decide : 2 ∣ 2) S).toAlgebra
local instance : Algebra ℤ_[2] S := ((algebraMap (B) S).comp (algebraMap ℤ_[2] (B))).toAlgebra
local instance : IsScalarTower ℤ_[2] (B) S := IsScalarTower.of_algebraMap_eq' rfl
local notation "J" => tateModule (picardDegreeZero K f dim) 2
local notation "T" => tateModuleMap 2 (picardDegreeZeroPullback f dim b.hom w)
local notation "H" => binaryOrdinaryFirst C
local notation "D" => binaryOrdinaryFirstPullback b
include w dim in
/-- Base change of the original Picard Tate lattice realizes ordinary
geometric first cohomology, including pullback by this deck transformation. -/
theorem exists_equivariantOrdinaryTateFibre (S : Type) [Field S] [Finite S] [CharP S 2] :
    ∃ u : (S ⊗[ℤ_[2]] (J)) ≃ₗ[S] (S ⊗[(B)] (H)),
      ∀ x, u ((T).baseChange S x) = (D).baseChange S (u x) := by
  have h₂ : IsUnit (2:K) := isUnit_iff_ne_zero.mpr (NeZero.ne _)
  obtain ⟨e,comm⟩ := exists_curveFirstTateFibre 2 1 f dim h₂
  let large := binaryFirstLargeEquiv C
  let d := e.trans large.symm
  let v : ((B) ⊗[ℤ_[2]] (J)) ≃ₗ[B] (H) :=
    { d with map_smul' := ZMod.map_smul d }
  have ev (x : (B) ⊗[ℤ_[2]] (J)) : v ((T).baseChange (B) x) = (D) (v x) := by
    apply large.injective
    change large (large.symm (e _)) = large ((D) (large.symm (e x)))
    rw [large.apply_symm_apply]
    refine (comm b.hom w x).trans ?_
    exact (congrArg (Stacks.EtaleCohomology.etaleConstantCohomologyPullback b.hom (B) 1)
      (large.apply_symm_apply (e x)).symm).trans (binaryFirstLargeEquiv_deck b (large.symm (e x))).symm
  let u := (AlgebraTensorModule.cancelBaseChange ℤ_[2] (B) S S (J)).symm.trans (v.baseChange (B) S _ _)
  have equivariant (x : S ⊗[ℤ_[2]] (J)) : u ((T).baseChange S x) = (D).baseChange S (u x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a z =>
      simp only [u,LinearEquiv.trans_apply,LinearMap.baseChange_tmul,AlgebraTensorModule.cancelBaseChange_symm_tmul,
        LinearEquiv.baseChange_tmul]
      exact congrArg (fun y : (H) ↦ a ⊗ₜ[B] y) (ev (1 ⊗ₜ[ℤ_[2]] z))
  exact ⟨u,equivariant⟩

include w dim in
/-- Each nontrivial residual character has its prescribed multiplicity on
ordinary geometric H¹ with binary coefficients extended to the character field. -/
theorem ordinaryFirstDeckRanks {p : ℕ} [Fact p.Prime] (odd : Odd p)
    (order : (CategoryTheory.End.of b.hom)^p = 1) {ζ : S} (prim : IsPrimitiveRoot ζ p) :
    2 * genus f = finrank S (Module.End.eigenspace ((D).baseChange S) 1) +
      (p-1) * finrank S (Module.End.eigenspace ((D).baseChange S) ζ) := by
  have h₂ : IsUnit (2:K) := isUnit_iff_ne_zero.mpr (NeZero.ne _)
  obtain ⟨u,equivariant⟩ := exists_equivariantOrdinaryTateFibre f dim b w S
  have calcRank := curveDeckEigenspaceRanks f dim h₂ b.hom w odd order prim
  exact calcRank.trans (congrArg₂ (·+·) (intertwinedRank u _ _ equivariant 1)
    (congrArg ((p-1)*·) (intertwinedRank u _ _ equivariant ζ)))

variable {U : Scheme.{0}} (j : U ⟶ C) [IsOpenImmersion j] [Subsingleton {x : C // x ∉ Set.range j}]
    (pres : ∀ x, x ∈ Set.range j ↔ b.hom x ∈ Set.range j)
include w dim pres in
/-- With at most one boundary point the same formula computes the compact
project cohomology of the open covering curve. -/
theorem compactFirstDeckRanks_oneBoundary {p : ℕ} [Fact p.Prime] (odd : Odd p)
    (order : (CategoryTheory.End.of b.hom)^p = 1) {ζ : S} (prim : IsPrimitiveRoot ζ p) :
    let op := (AddMonoidHom.toZModLinearMap 2 (M := binaryCompactFirst j) (M₁ := binaryCompactFirst j) (ParameterProjectiveLine.binaryCompactFirstPullback j b pres)).baseChange S
    2 * genus f = finrank S (Module.End.eigenspace op 1) +
      (p-1) * finrank S (Module.End.eigenspace op ζ) := by
  let F : Module.End (B) (binaryCompactFirst j) := AddMonoidHom.toZModLinearMap 2 (M := binaryCompactFirst j) (M₁ := binaryCompactFirst j) (ParameterProjectiveLine.binaryCompactFirstPullback j b pres)
  let e := (binaryFirstOneBoundary f j).baseChange (B) S _ _
  have equivariant (x : S ⊗[B] binaryCompactFirst j) : e (F.baseChange S x) = (D).baseChange S (e x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul a z => exact congrArg (fun y : (H) ↦ a ⊗ₜ[B] y) (binaryFirstOneBoundary_deck f j b pres z)
  exact (ordinaryFirstDeckRanks f dim b w odd order prim).trans
    (congrArg₂ (·+·) (intertwinedRank e _ _ equivariant 1).symm
      (congrArg ((p-1)*·) (intertwinedRank e _ _ equivariant ζ).symm))

end DimensionGrowth.Fourier
