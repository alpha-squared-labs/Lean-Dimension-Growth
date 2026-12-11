/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierDecompositionRestriction
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.Galois

/-! The actual extensions of a valuation to a possibly nonnormal fixed field
are the decomposition-group orbits of the geometric cosets. -/
public noncomputable section
open scoped Classical IntermediateField Pointwise
namespace DimensionGrowth.Fourier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F N : Type} [Field F] [Field N] [Algebra F N]
    (O : ValuationSubring N) (H : Subgroup (Gal(N/F)))
local notation "G" => Gal(N/F)
local notation "D" => O.decompositionSubgroup F
local notation "M" => IntermediateField.fixedField H
local notation "X" => ((G) ⧸ H)
local notation "V" => {v : ValuationSubring (M) // v.comap (algebraMap F (M)) = O.comap (algebraMap F N)}

private def conjugateFixedPlace (g : (G)) : (V) :=
  ⟨(g⁻¹ • O).comap (algebraMap (M) N), by
    rw [ValuationSubring.comap_comap,←IsScalarTower.algebraMap_eq,ValuationSubring.comap_algebraMap_pointwise_smul]⟩

private theorem conjugateFixedPlace_right (g : (G)) (h : H) :
    conjugateFixedPlace O H (g*h.val) = conjugateFixedPlace O H g := by
  apply Subtype.ext
  change ((g*h.val)⁻¹ • O).comap (algebraMap (M) N) = _
  rw [mul_inv_rev,mul_smul h.val⁻¹ g⁻¹ O]
  change ((h⁻¹ : H) • (g⁻¹ • O)).comap (algebraMap (M) N) = _
  have : SMulCommClass H (M) N := ⟨fun u z n ↦ by
    change u.val (z.val * n) = z.val * u.val n
    rw [map_mul,show u.val z.val = z.val from z.property u]⟩
  exact ValuationSubring.comap_algebraMap_pointwise_smul _ _

private def cosetFixedPlace : (X) → (V) :=
  Quotient.lift (conjugateFixedPlace O H) fun a b r ↦ by
    have h : a⁻¹*b ∈ H := (QuotientGroup.leftRel_apply).mp r
    have eq := conjugateFixedPlace_right O H a ⟨_,h⟩
    simpa only [mul_inv_cancel_left] using eq.symm

private theorem cosetFixedPlace_decomp (g : (D)) (t : (X)) :
    cosetFixedPlace O H (g • t) = cosetFixedPlace O H t := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective t
  apply Subtype.ext
  change ((g.val*a)⁻¹ • O).comap (algebraMap (M) N) = _
  rw [mul_inv_rev,mul_smul a⁻¹ g.val⁻¹ O,show g.val⁻¹ • O = O from (g⁻¹).property]
  rfl

private def orbitFixedPlace : Quotient (MulAction.orbitRel (D) (X)) → (V) :=
  Quotient.lift (cosetFixedPlace O H) fun _ u ⟨g,h⟩ ↦ h ▸ cosetFixedPlace_decomp O H g u

variable [FiniteDimensional F N] [IsGalois F N]

private theorem orbitFixedPlace_surjective : Function.Surjective (orbitFixedPlace O H) := by
  intro u
  obtain ⟨W,hw⟩ := ValuationSubring.exists_comap_eq u.val (algebraMap (M) N)
  have same : W.comap (algebraMap F N) = O.comap (algebraMap F N) := by
    exact (by rw [← u.property,←hw,ValuationSubring.comap_comap,←IsScalarTower.algebraMap_eq])
  obtain ⟨a,ha⟩ := ValuationSubring.exists_algEquiv_smul_eq_of_comap_eq same.symm
  refine ⟨Quotient.mk _ (QuotientGroup.mk a⁻¹),Subtype.ext ?_⟩
  change ((a⁻¹)⁻¹ • O).comap (algebraMap (M) N) = u.val
  rw [inv_inv,ha,hw]

private theorem orbitFixedPlace_injective : Function.Injective (orbitFixedPlace O H) := by
  intro u v
  induction u using Quotient.inductionOn with | h u =>
  induction v using Quotient.inductionOn with | h v =>
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective v
  intro eq
  have h : (a⁻¹ • O).comap (algebraMap (M) N) = (b⁻¹ • O).comap (algebraMap (M) N) :=
    congrArg Subtype.val eq
  obtain ⟨σ,hσ⟩ := ValuationSubring.exists_algEquiv_smul_eq_of_comap_eq h
  let t : (G) := σ.restrictScalars F
  have hh : t ∈ H := by
    rw [← IntermediateField.fixingSubgroup_fixedField H,IntermediateField.mem_fixingSubgroup_iff]
    intro c hc
    exact σ.commutes (⟨c,hc⟩ : M)
  have he : t • (a⁻¹ • O) = b⁻¹ • O := hσ
  let d : (D) := ⟨b*t*a⁻¹, by
    change (b*t*a⁻¹) • O = O
    rw [mul_smul (b*t) a⁻¹ O,mul_smul b t (a⁻¹ • O),he,smul_inv_smul b O]⟩
  apply Quotient.sound
  refine ⟨d⁻¹,?_⟩
  change QuotientGroup.mk ((b*t*a⁻¹)⁻¹*b) = QuotientGroup.mk a
  apply Quotient.sound
  apply QuotientGroup.leftRel_apply.mpr
  simpa [mul_assoc] using hh

/-- A decomposition orbit corresponds to one valuation ring in the fixed field,
with prescribed restriction. Neither the subgroup nor its fixed field needs to be normal. -/
def cosetOrbitsEquivValuationExtensions : Quotient (MulAction.orbitRel (D) (X)) ≃ (V) :=
  Equiv.ofBijective (orbitFixedPlace O H) ⟨orbitFixedPlace_injective O H,orbitFixedPlace_surjective O H⟩

/-- The ring belonging to the coset represented by g is literally the restriction
of the inverse translate of the chosen prolongation. -/
theorem cosetOrbitsEquivValuationExtensions_apply (g : (G)) :
    ((cosetOrbitsEquivValuationExtensions O H) (Quotient.mk _ (QuotientGroup.mk g))).val =
      (g⁻¹ • O).comap (algebraMap (M) N) := by rfl

end DimensionGrowth.Fourier
