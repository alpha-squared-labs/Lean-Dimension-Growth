/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityChartRingLift

/-! Adding one inequation to a chart is ordinary localization at its image
in the chart ring, including when that image is zero or nilpotent. -/
@[expose] public noncomputable section
namespace DimensionGrowth.EndpointOrthogonality
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {m : ℕ} (C : Chart K m) (p : Poly K m)

def chartPrependInequation : Chart K m := ⟨C.equations,p :: C.inequations⟩
local notation "D" => chartPrependInequation C p
local notation "r" => chartMap C p
local notation "awayR" => Localization.Away (r)

theorem chartDenominatorTail : IsUnit (chartMap (D) C.inequations.prod) := by
  have unit := chartMap_denominator (D)
  change IsUnit (chartMap (D) (p * C.inequations.prod)) at unit
  rw [map_mul] at unit
  exact isUnit_of_mul_isUnit_right unit

def chartOpenMap : chartRing C →+* chartRing (D) :=
  chartLift C (chartMap (D)) (fun _ hp ↦ chartMap_equation (D) hp) (chartDenominatorTail C p)

@[simp] theorem chartOpenMap_apply (z : Poly K m) :
    chartOpenMap C p (chartMap C z) = chartMap (D) z := chartLift_chartMap ..

def chartOpenBack : chartRing (D) →+* (awayR) :=
  let b := (algebraMap (chartRing C) (awayR)).comp (chartMap C)
  chartLift (D) b (fun z hz ↦ (congrArg (algebraMap (chartRing C) (awayR)) (chartMap_equation C hz)).trans (map_zero _)) (by
    change IsUnit (b (p * C.inequations.prod))
    rw [map_mul]
    exact (IsLocalization.Away.algebraMap_isUnit (S := awayR) (r)).mul
      ((chartMap_denominator C).map (algebraMap (chartRing C) (awayR))))

theorem chartOpenBack_apply (z : Poly K m) :
    chartOpenBack C p (chartMap (D) z) = algebraMap (chartRing C) (awayR) (chartMap C z) := by
  unfold chartOpenBack
  rw [chartLift_chartMap]
  rfl

theorem chartOpenMap_pivot : IsUnit (chartOpenMap C p (r)) := by
  rw [chartOpenMap_apply]
  exact chartMap_inequation (D) List.mem_cons_self

/-- Explicit ring equivalence over the ring of the parent chart. -/
def chartOpenEquiv : (awayR) ≃+* chartRing (D) := by
  let g := IsLocalization.Away.lift (S := awayR) (g := chartOpenMap C p) (r) (chartOpenMap_pivot C p)
  let b := chartOpenBack C p
  have g_apply (x : chartRing C) : g (algebraMap (chartRing C) (awayR) x) = chartOpenMap C p x :=
    IsLocalization.Away.lift_eq _ (chartOpenMap_pivot C p) x
  have left : (b.comp g).comp (algebraMap (chartRing C) (awayR)) = algebraMap (chartRing C) (awayR) := by
    apply chartRing_hom_ext C
    intro z
    change b (g (algebraMap (chartRing C) (awayR) (chartMap C z))) = _
    rw [g_apply,chartOpenMap_apply]
    exact chartOpenBack_apply C p z
  apply RingEquiv.ofRingHom g b
  · apply chartRing_hom_ext (D)
    intro z
    change g (chartOpenBack C p (chartMap (D) z)) = chartMap (D) z
    rw [chartOpenBack_apply,g_apply,chartOpenMap_apply]
  · exact IsLocalization.ringHom_ext (Submonoid.powers (r)) left

@[simp] theorem chartOpenEquiv_map (x : chartRing C) :
    chartOpenEquiv C p (algebraMap (chartRing C) (awayR) x) = chartOpenMap C p x :=
  IsLocalization.Away.lift_eq _ (chartOpenMap_pivot C p) x

theorem chartOpenLocalization : letI := (chartOpenMap C p).toAlgebra
    IsLocalization.Away (r) (chartRing (D)) := by
  let := (chartOpenMap C p).toAlgebra
  exact IsLocalization.isLocalization_of_algEquiv _ (.ofCommutes (chartOpenEquiv C p) (chartOpenEquiv_map C p))

end DimensionGrowth.EndpointOrthogonality
