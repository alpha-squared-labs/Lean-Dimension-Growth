/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierSubgroupPermutationEuler
public import Mathlib.FieldTheory.Galois.Infinite

/-! Geometric sheets of the spectrum of a possibly nonnormal fixed field,
with the action of the original absolute Galois group. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped IntermediateField
namespace DimensionGrowth.Fourier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F L : Type} [Field F] [Field L] [Algebra F L] [IsSepClosure F L]
  (N : FiniteGaloisIntermediateField F L) (H : Subgroup (Gal(N/F)))
local notation "M" => IntermediateField.fixedField H
local notation "G" => Gal(N/F)

@[expose] def fixedFieldSpecCover : FiniteEtaleOver (Spec (.of F)) :=
  MorphismProperty.Over.mk ⊤ (Spec.map (CommRingCat.ofHom (algebraMap F (M))))
    ⟨(IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance),
      etale_specMap_algebraMap_of_finite_separable F (M)⟩

variable (Ω : Type) [Field Ω] [Algebra L Ω] [Algebra F Ω] [IsScalarTower F L Ω]
  [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]
local notation "y₀" => algebraicClosureGeometricPoint F Ω
local notation "Y" => fixedFieldSpecCover N H
local notation "gmap" => galoisEquivEtaleFundamentalGroup F L Ω
local notation "res" => AlgEquiv.restrictNormalHom (F := F) (K₁ := L) N
local notation "emb" g:arg => (N.toIntermediateField.val.comp ((g : G).toAlgHom.comp (M).val))
local notation "fibre" => ((finiteEtaleFiberFunctor (y₀)).obj (Y))

private def fixedPoint (g : G) : fibre :=
  ⟨Spec.map (CommRingCat.ofHom ((algebraMap L Ω).comp (emb g).toRingHom)), by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change algebraMap L Ω ((emb g) (algebraMap F (M) a)) = algebraMap F Ω a
    rw [AlgHom.commutes,←IsScalarTower.algebraMap_apply]⟩

private theorem fixedPoint_eq (g h : G) :
    fixedPoint N H Ω g = fixedPoint N H Ω h ↔ g⁻¹*h ∈ H := by
  conv_rhs => rw [← IntermediateField.fixingSubgroup_fixedField H,IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro eq z hz
    have eqMap := Spec.map_injective (congrArg Subtype.val eq)
    have w := ConcreteCategory.congr_hom eqMap (⟨z,hz⟩ : M)
    change algebraMap L Ω (N.toIntermediateField.val (g z)) =
      algebraMap L Ω (N.toIntermediateField.val (h z)) at w
    have v := N.toIntermediateField.val.injective ((algebraMap L Ω).injective w)
    change g.symm (h z) = z
    rw [←v,g.symm_apply_apply]
  · intro eq
    apply Subtype.ext
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    have w := eq z.val z.property
    change g.symm (h z.val) = z.val at w
    have v := congrArg g w
    rw [g.apply_symm_apply] at v
    change algebraMap L Ω (N.toIntermediateField.val (g z.val)) =
      algebraMap L Ω (N.toIntermediateField.val (h z.val))
    rw [v]

private theorem fixedPoint_smul (σ : Gal(L/F)) (g : G) :
    (gmap) σ • fixedPoint N H Ω g = fixedPoint N H Ω ((res) σ * g) := by
  let s := Spec.map (CommRingCat.ofHom (emb g).toRingHom)
  have fac : (fixedPoint N H Ω g).val = Spec.map (CommRingCat.ofHom (algebraMap L Ω)) ≫ s := by
    rw [←Spec.map_comp]
    rfl
  apply Subtype.ext
  refine (galoisEquivEtaleFundamentalGroup_apply F L Ω (Y) σ (fixedPoint N H Ω g) s fac).trans ?_
  rw [←Spec.map_comp,←Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  apply congrArg (algebraMap L Ω)
  change σ (algebraMap N L (g z.val)) = algebraMap N L ((σ.restrictNormal N) (g z.val))
  exact (σ.restrictNormal_commutes N (g z.val)).symm

private def cosetPoint : ((G) ⧸ H) → fibre :=
  Quotient.lift (fixedPoint N H Ω) (fun a b h ↦ (fixedPoint_eq N H Ω a b).mpr (QuotientGroup.leftRel_apply.mp h))

private theorem cosetPoint_bijective : Function.Bijective (cosetPoint N H Ω) := by
  constructor
  · intro u v eq
    induction u using Quotient.inductionOn with | h a =>
    induction v using Quotient.inductionOn with | h b =>
    exact Quotient.sound (QuotientGroup.leftRel_apply.mpr ((fixedPoint_eq N H Ω a b).mp eq))
  · intro y
    let z := fixedPoint N H Ω 1
    have : PreGaloisCategory.IsConnected (Y) :=
      (isConnected_iff_connectedSpace_left _).mpr (inferInstanceAs (ConnectedSpace (Spec (.of (M)))))
    have : IsGaloisCategory (finiteEtaleFiberFunctor (y₀)) := Stacks.FundamentalGroup.isGaloisCategory_finiteEtaleFiberFunctor _
    obtain ⟨τ,hτ⟩ := Stacks.FundamentalGroup.exists_aut_app_eq_of_isConnected (finiteEtaleFiberFunctor (y₀)) (Y) z y
    obtain ⟨σ,rfl⟩ := (gmap).surjective τ
    refine ⟨QuotientGroup.mk ((res) σ),?_⟩
    change fixedPoint N H Ω ((res) σ) = y
    have h := fixedPoint_smul N H Ω σ 1
    rw [mul_one] at h
    exact h.symm.trans hτ

/-- The fibre of the spectrum of the fixed field consists of the actual cosets. -/
def fixedFieldGeometricSheets : ((G) ⧸ H) ≃ fibre :=
  Equiv.ofBijective (cosetPoint N H Ω) (cosetPoint_bijective N H Ω)

theorem fixedFieldGeometricSheets_equivariant (σ : Gal(L/F)) (z : (G) ⧸ H) :
    (gmap) σ • fixedFieldGeometricSheets N H Ω z =
      fixedFieldGeometricSheets N H Ω ((res) σ • z) := by
  induction z using Quotient.inductionOn with | h g =>
  exact fixedPoint_smul N H Ω σ g

end DimensionGrowth.Fourier
