/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffinePatterns
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityChartRingLift

/-! The affine equations of a zero pattern present its actual chart
ring, including nilpotents. The inverse variable represents
localization at the product of the nonvanishing tests. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EndpointOrthogonality
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {n : ℕ} (t z : Finset (Poly K n))

def patternChart : Chart K n := ⟨z.toList,(t \ z).toList⟩
local notation "D" => patternChart t z
local notation "I" => Ideal.span (↑(patternEquations t z) : Set (Poly K (n+1)))
local notation "q" => Ideal.Quotient.mk (I)
local notation "A" => Poly K (n+1) ⧸ (I)
local notation "b" => chartMap (D)
local notation "den" => (D).inequations.prod
local notation "lastVariable" => X (R := K) (Fin.last n)

private def base : Poly K n →+* (A) := (q).comp (rename Fin.castSucc).toRingHom

private theorem inverse_relation : (q) (lastVariable) * base t z (den) = 1 := by
  apply sub_eq_zero.mp
  have member : inverseEquation t z ∈ (I) := Ideal.subset_span (Finset.mem_insert_self ..)
  simpa [inverseEquation,base,patternChart] using Ideal.Quotient.eq_zero_iff_mem.mpr member

private theorem base_zero (f) (hf : f ∈ (D).equations) : base t z f = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨f,by simpa [patternChart] using hf,rfl⟩)))

local notation "forward" => chartLift (D) (base t z) (base_zero t z) (isUnit_iff_exists_inv'.mpr ⟨_,inverse_relation t z⟩)

private def substitute {R : Type} [CommRing R] (v : Poly K n →+* R) (a : R) : Poly K (n+1) →+* R :=
  eval₂Hom (v.comp C) (Fin.snoc (fun i ↦ v (X i)) a)

private theorem substitute_base {R : Type} [CommRing R] (v : Poly K n →+* R) (a : R) (f : Poly K n) :
    substitute v a (rename Fin.castSucc f) = v f := by
  have h : (substitute v a).comp (rename Fin.castSucc).toRingHom = v := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [substitute]
    · intro i; simp [substitute,Fin.snoc_castSucc]
  exact DFunLike.congr_fun h f

local notation "unitD" => chartMap_denominator (D)
local notation "v" => substitute (b) (↑((unitD).unit⁻¹))

private theorem substitute_zero (f) (hf : f ∈ patternEquations t z) : (v) f = 0 := by
  rcases Finset.mem_insert.mp hf with rfl|hf
  · rw [inverseEquation,map_sub,map_mul,substitute_base,map_one,sub_eq_zero]
    change (substitute (b) _ (lastVariable)) * (b) _ = 1
    have product : ∏ g ∈ t \ z, g = den := (Finset.prod_toList _).symm
    rw [product]
    rw [substitute,eval₂Hom_X',Fin.snoc_last]
    exact (congrArg (fun x : chartRing (D) ↦ (↑((unitD).unit⁻¹) : chartRing (D)) * x)
      (unitD).unit_spec.symm).trans (Units.inv_mul _)
  · obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    rw [substitute_base]
    exact chartMap_equation (D) (by simpa [patternChart] using hg)

private def backwardMap : (A) →+* chartRing (D) :=
  Ideal.Quotient.lift (I) (v) (fun _ hf ↦ (show (I) ≤ RingHom.ker (v) from
    Ideal.span_le.mpr (fun g hg ↦ substitute_zero t z g hg)) hf)

private theorem backward_base (f : Poly K n) : backwardMap t z (base t z f) = (b) f := substitute_base _ _ _

/-- The source is the localization of the quotient by the vanishing
tests. The target is cut out by the bounded list of polynomial
equations in one extra affine coordinate. -/
@[no_expose] def patternRingEquiv : chartRing (D) ≃+* (A) := by
  let φ := forward
  let θ := backwardMap t z
  have onBase (f : Poly K n) : φ ((b) f) = base t z f := chartLift_chartMap ..
  have original (f : Poly K n) : φ (θ (base t z f)) = base t z f :=
    (congrArg φ (backward_base t z f)).trans (onBase f)
  apply RingEquiv.ofRingHom φ θ
  · apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      simpa only [base,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,RingHom.id_apply,rename_C] using original (C c)
    · intro i
      cases i using Fin.lastCases with
      | cast i =>
        simpa only [base,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,RingHom.id_apply,rename_X] using original (X i)
      | last =>
        let w := base t z (den)
        have inv : (q) (lastVariable) * w = 1 := inverse_relation t z
        have fixed : φ (θ w) = w := original _
        change φ (θ ((q) (lastVariable))) = (q) (lastVariable)
        apply (isUnit_iff_exists_inv'.mpr ⟨_,inv⟩).mul_right_cancel
        calc
          φ (θ ((q) (lastVariable))) * w = φ (θ ((q) (lastVariable) * w)) := by rw [map_mul,map_mul,fixed]
          _ = 1 := by rw [inv,map_one,map_one]
          _ = (q) (lastVariable) * w := inv.symm
  · apply chartRing_hom_ext
    intro f
    exact (congrArg θ (onBase f)).trans (backward_base t z f)

theorem patternRingEquiv_base (f : Poly K n) : patternRingEquiv t z ((b) f) = (q) (rename Fin.castSucc f) :=
  chartLift_chartMap (D) (base t z) (base_zero t z) (isUnit_iff_exists_inv'.mpr ⟨_,inverse_relation t z⟩) f

def patternAlgEquiv : chartRing (D) ≃ₐ[K] (A) :=
  AlgEquiv.ofCommutes (patternRingEquiv t z) fun c ↦ by
    change patternRingEquiv t z ((b) (C c)) = (q) (C c)
    rw [patternRingEquiv_base,rename_C]

end DimensionGrowth.BettiPhaseGraph
