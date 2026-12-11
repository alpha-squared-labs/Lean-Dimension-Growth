/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityChartRingLift

/-! Appending equations to a chart takes the scheme-theoretic quotient of
its coordinate ring by their images, preserving the original denominator. -/
@[expose] public noncomputable section
namespace DimensionGrowth.EndpointOrthogonality
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {m : ℕ} (C : Chart K m) (L : List (Poly K m))

def chartAppendEquations : Chart K m := ⟨C.equations ++ L, C.inequations⟩

abbrev chartAppendedIdeal : Ideal (chartRing C) := Ideal.span (chartMap C '' {p | p ∈ L})
local notation "D" => chartAppendEquations C L
local notation "I" => chartAppendedIdeal C L

/-- The ring map of the closed inclusion. -/
def chartClosedMap : chartRing C →+* chartRing (D) :=
  chartLift C (chartMap (D)) (fun _ hp ↦ chartMap_equation (D) (List.mem_append_left _ hp))
    (chartMap_denominator (D))

@[simp] theorem chartClosedMap_apply (p : Poly K m) :
    chartClosedMap C L (chartMap C p) = chartMap (D) p := chartLift_chartMap ..

def chartClosedBack : chartRing (D) →+* chartRing C ⧸ (I) :=
  chartLift (D) ((Ideal.Quotient.mk (I)).comp (chartMap C)) (by
    intro p hp
    rcases List.mem_append.mp hp with mem | mem
    · change Ideal.Quotient.mk (I) (chartMap C p) = 0
      rw [chartMap_equation C mem,map_zero]
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨p,mem,rfl⟩))
    ((chartMap_denominator C).map (Ideal.Quotient.mk (I)))

theorem chartClosedBack_apply (p : Poly K m) :
    chartClosedBack C L (chartMap (D) p) = Ideal.Quotient.mk (I) (chartMap C p) := chartLift_chartMap ..

/-- The closed stratum retains the quotient scheme structure, including
nilpotents if the original chart or its intersection is nonreduced. -/
def chartClosedEquiv : chartRing C ⧸ (I) ≃+* chartRing (D) := by
  have van : (I) ≤ RingHom.ker (chartClosedMap C L) := Ideal.span_le.mpr (by
    rintro _ ⟨p,hp,rfl⟩
    exact (chartClosedMap_apply C L p).trans (chartMap_equation (D) (List.mem_append_right _ hp)))
  let g := Ideal.Quotient.lift (I) (chartClosedMap C L) (fun _ h ↦ van h)
  let b := chartClosedBack C L
  have left : (b.comp g).comp (Ideal.Quotient.mk (I)) = Ideal.Quotient.mk (I) := by
    apply chartRing_hom_ext C
    intro p
    change b (chartClosedMap C L (chartMap C p)) = _
    rw [chartClosedMap_apply]
    exact chartClosedBack_apply C L p
  have right : g.comp b = RingHom.id _ := by
    apply chartRing_hom_ext (D)
    intro p
    change g (chartClosedBack C L (chartMap (D) p)) = chartMap (D) p
    rw [chartClosedBack_apply]
    exact chartClosedMap_apply C L p
  exact RingEquiv.ofRingHom g b right (RingHom.ext fun x ↦ by
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun left r)

@[simp] theorem chartClosedEquiv_mk (x : chartRing C) :
    chartClosedEquiv C L (Ideal.Quotient.mk (I) x) = chartClosedMap C L x := rfl

theorem chartClosedMap_surjective : Function.Surjective (chartClosedMap C L) :=
  (chartClosedEquiv C L).surjective.comp Ideal.Quotient.mk_surjective

theorem chartClosedMap_ker : RingHom.ker (chartClosedMap C L) = (I) := by
  ext x
  change chartClosedMap C L x = 0 ↔ x ∈ (I)
  rw [←chartClosedEquiv_mk,← (chartClosedEquiv C L).map_zero, (chartClosedEquiv C L).injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

end DimensionGrowth.EndpointOrthogonality
