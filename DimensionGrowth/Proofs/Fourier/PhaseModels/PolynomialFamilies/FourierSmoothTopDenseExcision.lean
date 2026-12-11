/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactBoundaryDimension
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtComparison
import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientAnnihilator
import TauCeti.Topology.KrullDimension.Irreducible

/-! Excision of a proper closed subset from top compactly supported Ext,
on the specified compactification and at every finite coefficient level. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace DimensionGrowth
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- In an irreducible scheme of dimension at most `e+1`, the reduced closed
complement of a nonempty open has dimension at most `e`. -/
theorem fourierDenseOpen_complementDimension {W Z : Scheme.{0}} [IrreducibleSpace Z] [Nonempty W]
    (u : W ⟶ Z) [IsOpenImmersion u] (e : ℕ) (dim : topologicalKrullDim Z ≤ (e+1 : ℕ)) :
    ∃ (C : Scheme.{0}) (i : C ⟶ Z), IsClosedImmersion i ∧ Set.range i = (Set.range u)ᶜ ∧
      topologicalKrullDim C ≤ e := by
  let S : Closeds Z := ⟨(Set.range u)ᶜ,u.isOpenEmbedding.isOpen_range.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal S
  let i := I.subschemeι
  have hr : Set.range i = (Set.range u)ᶜ := by
    change Set.range I.subschemeι.base = _
    rw [Scheme.IdealSheafData.range_subschemeι,Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  refine ⟨_,i,inferInstance,hr,?_⟩
  have off : ¬ DenseRange i := by
    intro dense
    have full := dense.closure_range
    rw [hr,u.isOpenEmbedding.isOpen_range.isClosed_compl.closure_eq] at full
    have bad : u (Classical.arbitrary W) ∈ (Set.range u)ᶜ := full.symm ▸ Set.mem_univ _
    exact bad ⟨_,rfl⟩
  have le := (i.isClosedEmbedding.isInducing.topologicalKrullDim_add_one_le off).trans dim
  cases h : topologicalKrullDim I.subscheme with
  | bot => exact bot_le
  | coe x =>
    rw [h] at le
    cases x with
    | top =>
      have wrong : (⊤ : ℕ∞) ≤ (e+1 : ℕ) := by exact_mod_cast le
      exact False.elim ((ENat.coe_lt_top (e+1)).not_ge wrong)
    | coe n =>
      have hne : n+1 ≤ e+1 := by exact_mod_cast le
      exact_mod_cast Nat.le_of_succ_le_succ hne

/-- Removing any nonempty open's closed complement preserves the top Stacks
Ext of the constant finite coefficient sheaf on the original compactification. -/
def fourierStacksExt_denseOpenTop {K : Type} [Field K] [IsSepClosed K]
    {W Z X : Scheme.{0}} [IrreducibleSpace Z] [Nonempty W] (u : W ⟶ Z) [IsOpenImmersion u]
    (j : Z ⟶ X) [IsOpenImmersion j] (f : X ⟶ Spec (.of K)) [IsProper f]
    (e : ℕ) (dim : topologicalKrullDim Z ≤ (e+1 : ℕ)) (bound : FourierFiniteTypeDimensionBound K e)
    (N : ℕ) (pos : 0 < N) :
    fourierStacksConstantCompactExt j (ZMod N) (2*(e+1)) ≃+
      fourierStacksConstantCompactExt (u ≫ j) (ZMod N) (2*(e+1)) := by
  let existsC := fourierDenseOpen_complementDimension u e dim
  let C := existsC.choose
  let i := existsC.choose_spec.choose
  have hi : IsClosedImmersion i := existsC.choose_spec.choose_spec.1
  have outside := existsC.choose_spec.choose_spec.2.1
  have dC := existsC.choose_spec.choose_spec.2.2
  let R := ZMod N
  let F := (constantSheaf Z.smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R)
  let q := 2*e+1
  let H := extensionByZero (u ≫ j) R ⋙ sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat R) AddCommGrpCat) ⋙
    Sheaf.functorH.{0} X.smallEtaleTopology (q+1)
  have ne : NeZero N := ⟨pos.ne'⟩
  let exc := compactCohomology_exciseLowerDimension u j i f outside.ge e dC bound F N pos
    (coefficientAnnihilator_of_ring F (ZMod.natCast_self N)) q (by dsimp [q]; omega)
  let res := (H.mapIso (arithmeticPullbackConstant (ModuleCat.{0} R) u (ModuleCat.of R R))).addCommGroupIsoToAddEquiv
  rw [show 2*(e+1) = q+1 by dsimp [q]; omega]
  exact (fourierStacksConstantCompactExtEquiv j R _).symm.trans
    ((fourierStacksConstantCompactEquiv j R _).symm.trans (exc.trans
      (res.trans ((fourierStacksConstantCompactEquiv (u ≫ j) R _).trans
        (fourierStacksConstantCompactExtEquiv (u ≫ j) R _)))))

end DimensionGrowth
