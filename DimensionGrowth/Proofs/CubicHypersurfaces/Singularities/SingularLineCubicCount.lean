/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularLineSections
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularPlaneCubicCount
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-! The singular-line alternative of the ruled affine cubic estimate over every number field.
The inverse change of coordinates is integral and uniformly bounded, so
the width used for both the pencil parameters and its fibres is O_K(B). -/

public noncomputable section
open Module NumberField MvPolynomial
namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K]

/-- Write each original box point on its parallel plane with integral
coordinates (z,b). The same enlargement bounds the plane parameter. -/
theorem cubicPencil_boxCoordinates (a : Fin 2 → Fin 4) (j : Fin 7) (B : ℝ) (hB : 1 ≤ B)
    (x : Vec K 3) (box : x ∈ integralBox K 3 B) :
    let T := (28:ℝ)^finrank ℚ K*B
    ∃ h : K, integralWidth h T ∧ ∃ y ∈ integralBox K 2 T,
      cubicPencilAffineMap (fun i ↦ ((a i).val:K)) (j.val:K) h y = x := by
  let r := finrank ℚ K
  let R := B^((r:ℝ)⁻¹)
  have hR : 0 ≤ R := Real.rpow_nonneg (zero_le_one.trans hB) _
  have powR : R^r = B := Real.rpow_inv_natCast_pow (zero_le_one.trans hB) finrank_pos.ne'
  have coord (i) : HouseBound (x i) R := ⟨box.1 _, fun v ↦
    le_of_pow_le_pow_left₀ finrank_pos.ne' hR ((box.2 i v).trans_eq powR.symm)⟩
  let w (i) := ((a i).val:K)
  have coef (i) : HouseBound (w i) 3 := (HouseBound.natCast _).mono (by
    exact_mod_cast (show (a i).val ≤ 3 from Nat.le_of_lt_succ (a i).isLt))
  have slope : HouseBound (j.val:K) 6 := (HouseBound.natCast _).mono (by exact_mod_cast (show j.val ≤ 6 by omega))
  let b := x 0 - w 0*x 2
  let h := x 1 - w 1*x 2 - (j.val:K)*b
  have hb : HouseBound b (4*R) := ((coord 0).sub ((coef 0).mul (coord 2))).mono (by linarith)
  have hh : HouseBound h (28*R) :=
    (((coord 1).sub ((coef 1).mul (coord 2))).sub (slope.mul hb)).mono (by linarith)
  have width {v : K} (bound : HouseBound v (28*R)) : integralWidth v ((28:ℝ)^r*B) := by
    refine ⟨bound.1,fun p ↦ (pow_le_pow_left₀ (apply_nonneg ..) (bound.2 p) r).trans_eq ?_⟩
    rw [mul_pow,powR]
  let y := ![x 2,b]
  have pair (i : Fin 2) : integralWidth (y i) ((28:ℝ)^r*B) := by
    fin_cases i
    · exact width ((coord 2).mono (by linarith))
    · exact width (hb.mono (by linarith))
  refine ⟨h,width hh,y,⟨fun i ↦ (pair i).1,fun i ↦ (pair i).2⟩,?_⟩
  funext i
  fin_cases i <;> simp [cubicPencilAffineMap,y,h,b,w]

/-- The grid estimate for every affine plane cubic, including reducible
and nonreduced sections. -/
theorem planeCubic_grid (f : Poly K 2) (deg : f.totalDegree = 3) (T : ℝ) (hT : 1 ≤ T) :
    CardBound (zeroBox f T) (3*((3:ℝ)^finrank ℚ K*T)) := by
  classical
  obtain ⟨fin,size⟩ := integralWidth_card K T hT
  let S := fin.toFinset
  let Z := (Fintype.piFinset (fun _ : Fin 2 ↦ S)).filter (fun x ↦ eval x f = 0)
  have same : zeroBox f T = (Z : Set _) := by
    ext x
    change (x ∈ integralBox K 2 T ∧ eval x f = 0) ↔ x ∈ Z
    rw [show x ∈ Z ↔ (∀ i, integralWidth (x i) T) ∧ eval x f = 0 by
      simp only [Z,Finset.mem_filter,Fintype.mem_piFinset,S,Set.Finite.mem_toFinset]; rfl]
    exact and_congr_left fun _ ↦ ⟨fun hx i ↦ ⟨hx.1 i,hx.2 i⟩,fun hx ↦ ⟨fun i ↦ (hx i).1,fun i ↦ (hx i).2⟩⟩
  have nonempty : S.Nonempty := ⟨0,fin.mem_toFinset.mpr ⟨isIntegral_zero,fun v ↦ by
    rw [map_zero,zero_pow finrank_pos.ne']; linarith⟩⟩
  have pos : 0 < (S.card:ℚ≥0) := by exact_mod_cast nonempty.card_pos
  have nz : f ≠ 0 := by intro e; simp [e] at deg
  have sz := schwartz_zippel_totalDegree nz S
  have cross := (div_le_div_iff₀ (pow_pos pos 2) pos).mp sz
  have le : Z.card ≤ 3*S.card := by
    rw [deg,pow_two,← mul_assoc] at cross
    exact_mod_cast (le_of_mul_le_mul_right cross pos)
  rw [same]
  refine ⟨Z.finite_toSet,?_⟩
  rw [Set.ncard_coe_finset]
  calc
    (Z.card:ℝ) ≤ 3*S.card := by exact_mod_cast le
    _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [S,← Set.ncard_eq_toFinset_card _ fin] using size) (by norm_num)

private theorem boundImage {α β : Type} {A : Set α} {D : ℝ} (f : α → β) (b : CardBound A D) :
    CardBound (f '' A) D :=
  ⟨b.1.image _,(Nat.cast_le.mpr (Set.ncard_image_le b.1)).trans b.2⟩

/-- Every geometrically integral highest cubic with a geometric singular
line in its projective closure satisfies the complete affine box estimate
of the ruled affine cubic estimate. The constant precedes the choice of surface and line. -/
theorem affineRuledCubic_singularLine (K : Type) [Field K] [NumberField K] (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ f : Poly K 3, f.totalDegree = 3 → geoForm 3 (homogeneousComponent 3 f) →
      (∃ U : Submodule (Alg K) (Vec (Alg K) 4), finrank (Alg K) U = 2 ∧
        (U : Set _) ⊆ singularCone (geometric (homogenized f 3))) →
      ∀ B ≥ (2:ℝ), CardBound (zeroBox f B) (C*B^(1+ε)) := by
  classical
  obtain ⟨A,hA,count⟩ := singularPlaneCubic_count K ε hε
  let r := finrank ℚ K
  let W := (28:ℝ)^r
  let c := (3:ℝ)^r
  have hw : 1 ≤ W := one_le_pow₀ (by norm_num)
  have wp := zero_lt_one.trans_le hw
  have cp : 0 < c := by positivity
  refine ⟨c*W*A*W^ε+18*(3*(c*W)),by positivity,?_⟩
  rintro f deg top ⟨U,rank,sing⟩ B hB
  let T := W*B
  have unit : 1 ≤ B := by linarith
  have pb := zero_lt_one.trans_le unit
  have large : 2 ≤ T := hB.trans (le_mul_of_one_le_left pb.le hw)
  have tOne : 1 ≤ T := by linarith
  obtain ⟨a,j,D,exceptions,sections⟩ := singularLineCubic_pencil f top U rank sing
  let w (i) := ((a i).val:K)
  let s := (j.val:K)
  let g h := cubicPencilSection (homogenized f 3) w s h
  let fibre (h : K) := cubicPencilAffineMap w s h '' zeroBox (g h) T
  let I := {h : K | integralWidth h T} \ D
  let regular := ⋃ h : I, fibre h.val
  let exceptional := ⋃ h : D, fibre h.val
  have reg : CardBound regular (c*T*(A*T^ε)) := by
    apply cardBound_of_set_cover ((integralWidth_card K T tOne).subset (show I ⊆ _ from fun _ h ↦ h.1))
      regular (fun h ↦ fibre h.val) (fun _ hx ↦ Set.mem_iUnion.mp hx) (by positivity)
    intro h
    obtain ⟨d,sg,poles,irr⟩ := sections h.val
    exact boundImage _ (count (g h.val) T large d (irr h.property.2) sg poles)
  have ex : CardBound exceptional (18*(3*(c*T))) := by
    apply cardBound_of_set_cover exceptions exceptional (fun h ↦ fibre h.val) (fun _ hx ↦ Set.mem_iUnion.mp hx) (by positivity)
    exact fun h ↦ boundImage _ (planeCubic_grid _ (sections h.val).1 T tOne)
  have covered : zeroBox f B ⊆ regular ∪ exceptional := by
    intro x hx
    obtain ⟨h,hh,y,hy,eq⟩ := cubicPencil_boxCoordinates a j B unit x hx.1
    have mem : x ∈ fibre h := ⟨y,⟨hy,(cubicPencilSection_eval f deg w s h y).trans (eq ▸ hx.2)⟩,eq⟩
    by_cases bad : h ∈ D
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨h,bad⟩,mem⟩)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨h,hh,bad⟩,mem⟩)
  apply ((reg.union ex).subset covered).weaken
  have bigger : B ≤ B^(1+ε) := (Real.rpow_one B).symm.le.trans (Real.rpow_le_rpow_of_exponent_le unit (by linarith))
  calc
    c*T*(A*T^ε)+18*(3*(c*T)) = c*W*A*W^ε*B^(1+ε)+(18*(3*(c*W)))*B := by
      dsimp only [T]; rw [Real.mul_rpow wp.le pb.le,Real.rpow_add pb,Real.rpow_one]; ring
    _ ≤ _ := by rw [add_mul]; gcongr

end DimensionGrowth
