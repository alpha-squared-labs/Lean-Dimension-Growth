/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierSmoothTopTracePairing
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! At modulus two the trace injection on an integral chart is equivalent
to finiteness and the bound of two on the order of the compact top group. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A finite group with at most two elements embeds additively in the
two-element group. The trivial top group is allowed. -/
private theorem binaryCompactEmbedding (G : Type*) [AddCommGroup G] [Finite G] (small : Nat.card G ≤ 2) :
    ∃ t : G →+ ZMod 2, Function.Injective t := by
  by_cases trivial : Nat.card G ≤ 1
  · have := (Finite.card_le_one_iff_subsingleton (α := G)).mp trivial
    exact ⟨0,fun _ _ _ ↦ Subsingleton.elim ..⟩
  have order : Nat.card G = 2 := by omega
  let t := (zmodAddCyclicAddEquiv (isAddCyclic_of_prime_card order)).symm.trans
    (ZMod.ringEquivCongr order).toAddEquiv
  exact ⟨t.toAddMonoidHom,t.injective⟩

/-- A geometric chart test with only constant binary coefficients. -/
def FourierFiniteEtaleAffineBinaryBound (K : Type) [Field K] (d : ℕ) : Prop :=
  ∀ (W : Scheme.{0}) [IsIntegral W] [IsAffine W] (g : MvPolynomial (Fin d) K), g ≠ 0 →
    ∀ (π : W ⟶ Spec (.of (Localization.Away g))) [IsFinite π] [Etale π]
      (M : CompactificationOf (Over.mk (π ≫ Spec.algebraMap K (Localization.Away g)))),
      IsIntegral M.space → DenseRange M.immersion →
        let H := fourierStacksConstantCompactExt M.immersion (ZMod 2) (2*d)
        Finite H ∧ Nat.card H ≤ 2

theorem fourierFiniteEtaleAffineTrace_iff_binaryBound {K : Type} [Field K] (d : ℕ) :
    FourierFiniteEtaleAffineTrace K d 2 False ↔ FourierFiniteEtaleAffineBinaryBound K d := by
  constructor
  · intro pair W _ _ g nz π _ _ M integral dense
    obtain ⟨t,inj,_⟩ := pair W g nz π M integral dense
    let h := fourierConstantEtaleH0Dual W 2
    have emb := h.injective.comp inj
    exact ⟨Finite.of_injective _ emb,(Nat.card_le_card_of_injective _ emb).trans (by simp)⟩
  · intro bound W _ _ g nz π _ _ M integral dense
    obtain ⟨fin,small⟩ := bound W g nz π M integral dense
    obtain ⟨t,inj⟩ := binaryCompactEmbedding _ small
    let h := (fourierConstantEtaleH0Dual W 2).symm
    exact ⟨h.toAddMonoidHom.comp t,h.injective.comp inj,False.elim⟩

/-- The binary case of the standard smooth irreducible top-degree theorem
supplies the chart bound at every dimension. -/
theorem fourierFiniteEtaleAffineBinaryBound_of_smoothTop {K : Type} [Field K] (d : ℕ)
    (degree : FourierStacksBinaryTopDegree K 3 d) : FourierFiniteEtaleAffineBinaryBound K d := by
  intro W _ _ g _ π _ _ M integral dense
  let A := MvPolynomial (Fin d) K
  let R := Localization.Away g
  let v := Spec.algebraMap A R
  let f := Spec.algebraMap K A
  have : IsOpenImmersion v := IsOpenImmersion.of_isLocalization g
  have : SmoothOfRelativeDimension d f := phaseProjection_polynomialSmooth K d
  have comp {Y Z : Scheme} (a : Y ⟶ Z) (b : Z ⟶ Spec (.of K)) [SmoothOfRelativeDimension 0 a]
      [SmoothOfRelativeDimension d b] : SmoothOfRelativeDimension d (a ≫ b) :=
    Nat.zero_add d ▸ (inferInstanceAs (SmoothOfRelativeDimension (0+d) (a ≫ b)))
  have : SmoothOfRelativeDimension d (v ≫ f) := comp v f
  have eq : v ≫ f = Spec.algebraMap K R := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact (IsScalarTower.algebraMap_apply K A R x).symm
  have : SmoothOfRelativeDimension d (Spec.algebraMap K R) := eq ▸ this
  have := comp π (Spec.algebraMap K R)
  have : Smooth (π ≫ Spec.algebraMap K R) := SmoothOfRelativeDimension.smooth d _
  have := LocallyOfFiniteType.isLocallyNoetherian (π ≫ Spec.algebraMap K R)
  have : IsNoetherian W := {}
  obtain ⟨fin,small⟩ := degree W (π ≫ Spec.algebraMap K R) M integral dense
  exact ⟨fin,Nat.le_of_lt_succ small⟩

end DimensionGrowth
