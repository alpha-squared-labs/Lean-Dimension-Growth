/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannHeightCount
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.QuotientBoxIntersection
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane

/-! A rational point on the good open of a rational linear space.
Its relative height is controlled by the last minimum even when the
exceptional equation has coefficients only over the algebraic closure. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem minimumFrame_openWitness (K : Type) [Field K] [NumberField K] (n s D : ℕ) (hs : 0 < s) :
    ∃ c ≥ (1:ℝ), ∀ (W : Submodule K (Vec K n)), finrank K W = s →
      ∀ (G : Poly (Alg K) n) (r : ℕ), G.IsHomogeneous r → 0 < r → r ≤ D →
      (∃ x ∈ W, eval (extendVec (algebraMap K (Alg K)) x) G ≠ 0) →
      ∃ p : Point K n, p.rep ∈ W ∧ eval (extendVec (algebraMap K (Alg K)) p.rep) G ≠ 0 ∧
        p.mulHeight ≤ c*relMinimum W s := by
  classical
  let k := finrank ℚ K
  let E := ((D:ℝ)+1)^k
  let C := (s:ℝ)^k*E*2
  have es : 1 ≤ E := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg D))
  have cs : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by exact_mod_cast hs : (1:ℝ) ≤ s)) es) (by norm_num)
  refine ⟨C,cs,?_⟩
  intro W rk G r hom hr small ⟨x,hx,nx⟩
  let ι := algebraMap K (Alg K)
  let L := relMinimum W s
  have unit : 1 ≤ L := relMinimum_one_le W hs (rk ▸ le_rfl)
  obtain ⟨z,_,span,box⟩ := frame_of_minimumWidths W rk (fun _ ↦ 2*L) (fun i ↦
    mul_le_mul_of_nonneg_left (relMinimum_mono W (by omega) (rk ▸ le_rfl)) (by norm_num))
  let M := (Matrix.of z)ᵀ
  have cols : M.col = z := rfl
  have range : LinearMap.range M.mulVecLin = W := by rw [Matrix.range_mulVecLin,cols,span]
  let Q := linearPullback (M.map ι).mulVecLin G
  have ev (v : Vec K s) : eval (extendVec ι v) Q = eval (extendVec ι (M *ᵥ v)) G := by
    rw [show Q = _ from rfl,eval_linearPullback]
    exact congrArg (fun w ↦ eval w G) (funext fun i ↦ (ι.map_mulVec M v i).symm)
  have nz : Q ≠ 0 := by
    obtain ⟨v,hv⟩ := range.symm ▸ hx
    intro zero
    exact nx (hv ▸ (ev v).symm.trans (zero ▸ map_zero _))
  obtain ⟨u,hit⟩ := boundedPolynomialValue Q nz ((linearPullback_totalDegree_le _ G).trans (hom.totalDegree_le.trans small))
  let v : Vec K s := fun i ↦ ((u i).val : K)
  let y := M *ᵥ v
  have openPt : eval (extendVec ι y) G ≠ 0 := by
    rw [← ev,show extendVec ι v = fun i ↦ ((u i).val : Alg K) from funext fun i ↦ map_natCast ι _]; exact hit
  have ny : y ≠ 0 := by
    intro zero; apply openPt
    rw [zero,show extendVec ι (0 : Vec K n) = 0 from funext fun _ ↦ map_zero ι]
    simpa [zero_pow hr.ne'] using hom.eval_smul (0:Alg K) (0 : Vec (Alg K) n)
  have inW : y ∈ W := range ▸ LinearMap.mem_range_self M.mulVecLin v
  let p := Projectivization.mk K y ny
  obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep K y ny
  change (a:K) • y = p.rep at rep
  refine ⟨p,rep ▸ W.smul_mem (a:K) inW,?_,?_⟩
  · rw [← rep, show extendVec ι ((a:K) • y) = ι a • extendVec ι y from funext fun i ↦ map_mul ι _ _,hom.eval_smul]
    exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero ι).mpr a.ne_zero)) openPt
  · have vb : v ∈ integralBox K s E := by
      refine ⟨fun i ↦ isIntegral_natCast _,fun i w ↦ ?_⟩
      change w ((u i).val : K)^k ≤ ((D:ℝ)+1)^k
      rw [w.map_natCast]
      gcongr
      exact_mod_cast (u i).isLt.le
    rw [Projectivization.mulHeight_mk]
    apply height_of_integralWidth y (one_le_mul_of_one_le_of_one_le cs unit)
    intro j
    have col : (fun i ↦ z i j) ∈ integralBox K s (2*L) := ⟨fun i ↦ (box i).1 j,fun i ↦ (box i).2 j⟩
    have val := integralDot_width (zero_le_one.trans es) (by positivity : 0 ≤ 2*L) vb col
    change integralWidth ((fun i ↦ z i j) ⬝ᵥ v) (C*L)
    rw [dotProduct_comm,show C*L = (s:ℝ)^k*E*(2*L) by dsimp only [C]; ring]
    exact val

end DimensionGrowth
