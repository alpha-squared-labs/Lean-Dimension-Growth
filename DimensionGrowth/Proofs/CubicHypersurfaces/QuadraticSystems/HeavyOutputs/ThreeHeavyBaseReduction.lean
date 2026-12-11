/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBaseReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyPencilCount

/-! The remaining local statement in the count for cones over cubic fivefolds counts quotient classes on
one retained binary-pencil hyperplane. The original-point sum, including
the two omitted hyperplanes, follows from it. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- At most one finite slope may be exceptional. The light values come
from the same enlarged original box as the short displacement space. -/
def fivefoldThreeHeavyPlaneEstimate (K : Type) [Field K] [NumberField K] (A : ℝ) : Prop :=
  ∀ M ≥ (1:ℝ), ∀ η > (0:ℝ), ∃ C > (0:ℝ), ∀ (F : Poly K 9) (B : ℝ) (G : Poly K 7)
    (w : Vec ℝ 7) (L : Vec K 9 →ₗ[K] Vec K 7), geoForm 3 F → 2 ≤ B → effective F = 7 →
    ¬singularCodim F 1 → coeffHeight F < B^(19/25:ℝ) → fivefoldHeavyFrame A F B G w L →
    w (Tuple.sort w 3) ≤ 1/2 → ∃ e : K, threeHeavyPlaneClasses (threeHeavyBaseMap L (Tuple.sort w))
      (zeroBox F (M*B)) (M*B) η C e

theorem fivefoldThreeHeavyEstimate_of_planes (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (A : ℝ) (localCount : fivefoldThreeHeavyPlaneEstimate K A) :
    fivefoldThreeHeavyEstimate K A := by
  obtain ⟨d,hd,sum⟩ := threeHeavy_pencilCount lattice K
  obtain ⟨c,hc,cut⟩ := quotientIntersectionBox boxes K 9
  intro M hM η hη
  obtain ⟨C,hC,planes⟩ := localCount M hM η hη
  have mp := zero_lt_one.trans_le hM
  refine ⟨(c+d*C)*M^(7+η),by positivity,?_⟩
  intro F B G w L geo hB rank normal low frame mid
  let σ := Tuple.sort w
  let R := M*B
  let X := zeroBox F R
  have unit : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le unit
  have ru := one_le_mul_of_one_le_of_one_le hM unit
  have rp := zero_lt_one.trans_le ru
  obtain ⟨e,perPlane⟩ := planes F B G w L geo hB rank normal low frame mid
  obtain ⟨sur,model,weights,_,_,_,_,_,cases⟩ := frame
  have geoG := surjectiveQuotient_geoForm L sur geo model
  have rankG := (surjectiveQuotient_effective L sur model).symm.trans rank
  obtain ⟨heavy,_,binary⟩ := cases.resolve_right (fun four ↦ (not_lt_of_ge mid) four.1)
  obtain ⟨E,degree,proper,chart⟩ := threeHeavy_chartTest geoG σ e
  let S := {p ∈ fivefoldHeavyFibrePoints F G w L R | eval (L p) E ≠ 0}
  have exception := cut 7 L F G E sur model geo degree proper R ru
  have main := sum G L σ X S R η C e rankG binary ru hC (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.1.1.1) perPlane (by
    rintro p ⟨⟨⟨_,collision⟩,_,cases⟩,ok⟩
    obtain ⟨finiteSlope,away⟩ := chart (L p) ok
    have full := (cases.resolve_right (fun four ↦ (not_lt_of_ge mid) four.1)).2
    have dim := threeHeavy_fibreDirections geoG.1 rankG weights heavy mid collision
    exact ⟨finiteSlope,away,(by decide : 1 ≤ 2).trans dim,full⟩)
  have all := (exception.union main).subset (S := fivefoldHeavyFibrePoints F G w L R) (by
    intro p hp
    by_cases ev : eval (L p) E = 0
    · exact Or.inl ⟨hp.1.1,ev⟩
    · exact Or.inr ⟨hp,ev⟩)
  apply all.weaken
  norm_num only [Nat.cast_ofNat,show (9:ℝ)-2 = 7 by norm_num]
  calc
    _ ≤ c*R^(7+η)+(d*C)*R^(7+η) := add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ru (by linarith)) hc.le) le_rfl
    _ = ((c+d*C)*M^(7+η))*B^(7+η) := by
      rw [← add_mul,show R = M*B from rfl,Real.mul_rpow mp.le bp.le]; ring

end DimensionGrowth
