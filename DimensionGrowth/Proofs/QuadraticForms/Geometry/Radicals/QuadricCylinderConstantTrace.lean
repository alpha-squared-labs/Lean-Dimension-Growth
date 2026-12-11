/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricCylinderCoverEquation
import all DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonConstructiblePlaneCurve

/-! A nonzero binary quadratic level with constant additive phase. The
quadratic character trace is the difference between the counts of the
integral quadratic and quartic covers. -/
public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k]

theorem cylinder_square_difference (odd : ringChar k≠2) (f : k → ℂ) :
    (∑ y : k,(quadraticChar k y:ℂ)*f y)=(∑ y : k,f (y^2))-(∑ y : k,f y) := by
  have square : (∑ y : k,f (y^2))=∑ y : k,((quadraticChar k y:ℂ)+1)*f y := by
    calc
      _ = ∑ y : k,∑ x : k,if x^2=y then f y else 0 := by rw [sum_comm];simp
      _ = _ := by
        apply sum_congr rfl
        intro y _
        have card : ((univ.filter (fun x : k ↦ x^2=y)).card : ℤ)=quadraticChar k y+1 := by
          simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts odd y
        rw [←sum_filter,sum_const,nsmul_eq_mul]
        exact congrArg (·*f y) (by exact_mod_cast card)
  rw [square,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

private theorem cylinder_count (a b : k) (e : ℕ) :
    (∑ x : k,∑ y : k,if x^2=a*y^e+b then (1:ℂ) else 0)=
      (({x | eval x (quadricCylinderEquation e a b)=0} : Set _).ncard:ℂ) := by
  let S : Set (Vec k 2) := {x | eval x (quadricCylinderEquation e a b)=0}
  have eq : S.toFinset=univ.filter (·∈S) := by ext;simp
  change _=(S.ncard:ℂ)
  rw [Set.ncard_eq_toFinset_card',eq,natCast_card_filter,←(finTwoArrowEquiv k).symm.sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  change (if _ then _ else _)=(if eval ![x,y] (quadricCylinderEquation e a b)=0 then _ else _)
  simp [quadricCylinderEquation,sub_eq_zero]

theorem quadricCylinder_constantSigned : ∃ A≥(0:ℝ),∀ (k : Type) [Field k] [Fintype k],4<ringChar k →
    ∀ (a b : k),a≠0 → b≠0 →
    ‖∑ x : k,∑ y : k,(quadraticChar k y:ℂ)*(if x^2=a*y^2+b then 1 else 0)‖≤A*Real.sqrt (residueSize k) := by
  obtain ⟨A,nonneg,count⟩ := Marmon.groundPlaneCount 4
  refine ⟨2*A,by positivity,?_⟩
  intro k _ _ high a b ha hb
  let N (e : ℕ) := ({x | eval x (quadricCylinderEquation e a b)=0} : Set _).ncard
  let q := residueSize k
  have each (e : ℕ) (pos : 0<e) (le : e≤4) : |(N e:ℝ)-q|≤A*Real.sqrt q := by
    have en : (e:k)≠0 := by
      rw [Ne,CharP.cast_eq_zero_iff k (ringChar k)]
      exact Nat.not_dvd_of_pos_of_lt pos (by omega)
    exact count k _ ((quadricCylinderEquation_degree e a b).trans (max_le (by decide) le))
      (quadricCylinderEquation_geometric e en a b ha hb)
  have diff (x : k) : (∑ y : k,(quadraticChar k y:ℂ)*(if x^2=a*y^2+b then 1 else 0))=
      (∑ y : k,if x^2=a*y^4+b then (1:ℂ) else 0)-(∑ y : k,if x^2=a*y^2+b then (1:ℂ) else 0) := by
    have power (y : k) : (y^2)^2=y^4 := by ring
    have h := cylinder_square_difference (by omega : ringChar k≠2) (fun y : k ↦ if x^2=a*y^2+b then 1 else 0)
    change (∑ y : k,(quadraticChar k y:ℂ)*(if x^2=a*y^2+b then 1 else 0))=
      (∑ y : k,if x^2=a*(y^2)^2+b then (1:ℂ) else 0)-(∑ y : k,if x^2=a*y^2+b then (1:ℂ) else 0) at h
    simp_rw [power] at h
    exact h
  simp_rw [diff]
  rw [sum_sub_distrib,cylinder_count,cylinder_count]
  change ‖(N 4:ℂ)-(N 2:ℂ)‖≤_
  have realNorm : ‖(N 4:ℂ)-(N 2:ℂ)‖=|(N 4:ℝ)-(N 2:ℝ)| := by
    rw [←Real.norm_eq_abs,←Complex.norm_real]
    push_cast
    rfl
  rw [realNorm]
  have upper := abs_le.mp (each 4 (by decide) le_rfl)
  have lower := abs_le.mp (each 2 (by decide) (by decide))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end DimensionGrowth
