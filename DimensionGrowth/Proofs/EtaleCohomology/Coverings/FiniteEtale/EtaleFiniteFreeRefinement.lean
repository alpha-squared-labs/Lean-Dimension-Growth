/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteFreeWeil
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteGeometricSection
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.AlgebraicGeometry.Pullbacks

/-! Étale covers upstairs over a finite free affine morphism admit a refinement pulled
back from a single surjective étale map on the base, including at the ramification locus. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open FiniteFreeWeil
set_option quotPrecheck false

variable (A B C : CommRingCat.{0}) [Algebra A B] [Algebra B C]
  [mfin : Module.Finite A B] [mfree : Module.Free A B] [Algebra.Etale B C]
include mfin mfree in
/-- A finite basis for the given module, allowing the base ring to be the zero ring. -/
def finiteFreeChosenBasis : Σ n : ℕ, Module.Basis (Fin n) A B := by
  apply Classical.choice
  cases subsingleton_or_nontrivial A with
  | inl h =>
    have : Subsingleton B := (algebraMap A B).codomain_trivial
    exact ⟨⟨0,Module.Basis.empty B⟩⟩
  | inr h => exact ⟨⟨_,Module.finBasis A B⟩⟩

local notation "wPres" => Algebra.Presentation.ofFinitePresentation B C
local notation "wBasis" => (finiteFreeChosenBasis A B).2
local notation "W" => RepresentingAlgebra (wPres) (wBasis)

/-- Every geometric point of the base lifts to the Weil restriction of a surjective
étale affine cover. The finite algebra of the fibre may have nilpotents. -/
theorem finiteFreeWeil_geometricPoint (cover : Function.Surjective (Spec.algebraMap B C))
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra A Ω] : Nonempty (W →ₐ[A] Ω) := by
  let Q := B ⊗[A] Ω
  let : Algebra Ω Q := Algebra.TensorProduct.rightAlgebra
  have : Module.Finite Ω Q := Module.Finite.equiv (Algebra.TensorProduct.commRight A Ω B).toLinearEquiv
  obtain ⟨h⟩ := finiteGeometricEtaleCover_lift B C (.of Q) Ω cover
  exact ⟨(homEquivOfPresentation Ω (wPres) (wBasis)).symm h⟩

/-- The affine Weil restriction of a surjective étale cover over a finite free
algebra is itself surjective étale over the original base. -/
theorem finiteFreeWeil_surjective (cover : Function.Surjective (Spec.algebraMap B C)) :
    Function.Surjective (Spec.algebraMap A W) := by
  intro x
  let Ω := AlgebraicClosure ((Spec A).residueField x)
  let p := Spec.algebraMap ((Spec A).residueField x) Ω ≫ (Spec A).fromSpecResidueField x
  let a := Spec.preimage p
  let : Algebra A Ω := a.hom.toAlgebra
  obtain ⟨h⟩ := finiteFreeWeil_geometricPoint A B C cover Ω
  let t : CommRingCat.of W ⟶ .of Ω := CommRingCat.ofHom h.toRingHom
  have w : CommRingCat.ofHom (algebraMap A W) ≫ t = a := by ext b; exact h.commutes b
  have eq : Spec.map t ≫ Spec.algebraMap A W = p :=
    (Spec.map_comp _ _).symm.trans ((congrArg Spec.map w).trans (Spec.map_preimage p))
  exact ⟨Spec.map t default,(congrArg (fun h ↦ h (default : Spec (.of Ω))) eq).trans
    ((Spec A).fromSpecResidueField_apply x _)⟩

/-- The universal point of the Weil restriction is a section of the étale cover
over the pullback to that neighbourhood. -/
def finiteFreeWeil_lift :
    pullback (Spec.algebraMap A B) (Spec.algebraMap A W) ⟶ Spec C := by
  let sq := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A B W)
  exact sq.isoPullback.inv ≫ Spec.map (CommRingCat.ofHom (universalPointOfPresentation (wPres) (wBasis)).toRingHom)

theorem finiteFreeWeil_lift_fac :
    finiteFreeWeil_lift A B C ≫ Spec.algebraMap B C =
      pullback.fst (Spec.algebraMap A B) (Spec.algebraMap A W) := by
  let sq := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A B W)
  let h := universalPointOfPresentation (wPres) (wBasis)
  have eq : CommRingCat.ofHom (algebraMap B C) ≫ CommRingCat.ofHom h.toRingHom =
      CommRingCat.ofHom (S := B ⊗[A] W) Algebra.TensorProduct.includeLeftRingHom := by
    ext x
    exact h.commutes x
  change (sq.isoPullback.inv ≫ Spec.map (CommRingCat.ofHom h.toRingHom)) ≫ Spec.algebraMap B C = _
  rw [Category.assoc,← Spec.map_comp,eq]
  exact sq.isoPullback_inv_fst

variable {Z : Scheme.{0}}

/-- A single surjective affine étale base neighbourhood refines any surjective étale
cover of a finite free affine scheme, even when the finite free map ramifies. -/
theorem finiteFreeEtaleSurjection_refinement (u : Z ⟶ Spec B) [Etale u] (cover : Function.Surjective u) :
    ∃ (D : CommRingCat.{0}) (g : Spec D ⟶ Spec A), Etale g ∧ Function.Surjective g ∧
      ∃ l : pullback (Spec.algebraMap A B) g ⟶ Z, l ≫ u = pullback.fst _ _ := by
  obtain ⟨E, j, hj, surj⟩ := etaleSurjection_affineRefinement u cover
  let a := Spec.preimage (j ≫ u)
  let : Algebra B E := a.hom.toAlgebra
  have ea : Spec.algebraMap B E = j ≫ u := Spec.map_preimage _
  have e : Etale (Spec.map a) := (Spec.map_preimage (j ≫ u)).symm ▸ (inferInstanceAs (Etale (j ≫ u)))
  have : Algebra.Etale B E := RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp e)
  let P := Algebra.Presentation.ofFinitePresentation B E
  let D := RepresentingAlgebra P ((finiteFreeChosenBasis A B).2)
  refine ⟨.of D,Spec.algebraMap A D,(HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr (inferInstanceAs (Algebra.Etale A D))),
    finiteFreeWeil_surjective A B E (ea.symm ▸ surj),finiteFreeWeil_lift A B E ≫ j,?_⟩
  rw [Category.assoc,← ea]
  exact finiteFreeWeil_lift_fac A B E

end DimensionGrowth.EtaleCompactSections
