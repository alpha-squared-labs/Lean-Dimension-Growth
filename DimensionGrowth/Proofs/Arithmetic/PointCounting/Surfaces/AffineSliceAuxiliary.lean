/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineDilationPoints
public import DimensionGrowth.Statements.Reductions

/-! The auxiliary degree for an affine cubic in the large coefficient range
of the coarse coefficient-height cutoff. Both the coefficient height and the lifted points are evaluated
on the same projective cubic. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- A single change of chart keeps all the box points at relative height
O(B) and gives coefficient height at least a fixed multiple of B^d for
any d strictly below 3+ν. The constants are uniform in the affine equation. -/
theorem affineSlice_dilation_exponent (K : Type) [Field K] [NumberField K] (ν c d : ℝ)
    (hd : 0 < d) (gap : d < 3+ν) (hc : 0 < c) :
    ∃ M ≥ (1:ℝ), ∃ s > (0:ℝ), ∀ (f : Poly K 3) (B : ℝ), 2 ≤ B → f.totalDegree = 3 →
      c*B^ν ≤ coeffHeight (homogeneousComponent 3 f) →
      ∃ (l : K) (nl : l ≠ 0) (a : Vec K 3),
        s*B^d ≤ coeffHeight (affineCubicClosure f l a) ∧
        ∀ x ∈ integralBox K 3 B, (dilationPoint a nl x).mulHeight ≤ M*B := by
  classical
  have den := hd.trans gap
  let p := d/(3+ν)
  have hp : 0 < p := div_pos hd den
  have loss : 0 < 1-p := sub_pos.mpr ((div_lt_one den).mpr gap)
  obtain ⟨T,C,hC,specialize⟩ := affineDilation_specialization K 3 3 loss (by linarith)
  let shift (t : ℤ) (i : Fin 3) := t^(4^i.val)
  obtain ⟨M,hM,points⟩ := dilationPoint_box K (T.image shift)
  have pC : 0 < C := zero_lt_one.trans_le hC
  refine ⟨M,hM,c^p/C,div_pos (Real.rpow_pos_of_pos hc _) pC,?_⟩
  intro f B hB deg high
  have bp : 0 < B := by linarith
  obtain ⟨l,nl,scale,box⟩ := points B hB
  have nz : homogeneousComponent 3 f ≠ 0 := by
    have nf : f ≠ 0 := fun eq ↦ by simp [eq] at deg
    obtain ⟨i,hi,maximal⟩ := f.support.exists_max_image (fun s ↦ s.degree) (support_nonempty.mpr nf)
    have top : i.degree = 3 := (le_antisymm (le_totalDegree hi) (Finset.sup_le maximal)).trans deg
    intro eq
    exact (mem_support_iff.mp hi) (by
      simpa [coeff_homogeneousComponent,top] using congrArg (fun g : Poly K 3 ↦ g.coeff i) eq)
  obtain ⟨t,ht,height⟩ := specialize f ((l:K)^3) deg.le nz (pow_ne_zero _ nl)
  let a (i : Fin 3) : K := (shift t i : K)
  let Q := affineCubicClosure f (l:K) a
  have origin := affineCubicClosure_origin f deg (l:K) a
  have coord (i : Fin 3) : a i = (t:K)^((3+1)^i.val) := by simp only [a,shift,Int.cast_pow]
  have lower := height Q (affineCubicClosure_homogeneous f (l:K) a).totalDegree_le
    (origin.trans (congrArg (fun v : Vec K 3 ↦ eval v f) (funext coord))) (affineCubicClosure_boundary f (l:K) a)
  rw [sub_sub_cancel] at lower
  have scaled : c*B^(3+ν) ≤ Height.mulHeight₁ ((l:K)^3)*coeffHeight (homogeneousComponent 3 f) := by
    rw [Real.rpow_add bp,Real.rpow_ofNat]
    calc
      _ = (B^3)*(c*B^ν) := by ring
      _ ≤ _ := mul_le_mul scale high (mul_nonneg hc.le (Real.rpow_nonneg bp.le _)) (Height.mulHeight₁_pos _).le
  have power : (3+ν)*p = d := by dsimp [p]; field_simp
  refine ⟨l,nl,a,?_,box _ (Finset.mem_image_of_mem shift ht)⟩
  have bound := (Real.rpow_le_rpow (mul_nonneg hc.le (Real.rpow_nonneg bp.le _)) scaled hp.le).trans lower
  rw [Real.mul_rpow hc.le (Real.rpow_nonneg bp.le _), ← Real.rpow_mul bp.le, power] at bound
  change c^p/C*B^d ≤ coeffHeight Q
  rw [div_mul_eq_mul_div,div_le_iff₀ pC]
  linarith

theorem affineSlice_dilation (K : Type) [Field K] [NumberField K] (ν c : ℝ)
    (threshold : 6-3*Real.sqrt 3 < ν) (hc : 0 < c) :
    ∃ M ≥ (1:ℝ), ∃ s > (0:ℝ), ∀ (f : Poly K 3) (B : ℝ), 2 ≤ B → f.totalDegree = 3 →
      c*B^ν ≤ coeffHeight (homogeneousComponent 3 f) →
      ∃ (l : K) (nl : l ≠ 0) (a : Vec K 3),
        s*B^(9-3*Real.sqrt 3) ≤ coeffHeight (affineCubicClosure f l a) ∧
        ∀ x ∈ integralBox K 3 B, (dilationPoint a nl x).mulHeight ≤ M*B := by
  have root : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact affineSlice_dilation_exponent K ν c (9-3*Real.sqrt 3) (by linarith) (by linarith) hc

theorem auxiliaryDegree_of_heightExponent (K : Type) [Field K] [NumberField K]
    (aux : Claim.surfaceAndConicCovers) (M s d β η : ℝ) (hM : 1 ≤ M) (hs : 0 < s) (hη : 0 < η)
    (hβ : 0 ≤ β) (exponent : Real.sqrt 3/2+d*(-1/(6*Real.sqrt 3)) ≤ β) :
    ∃ D > (0:ℝ), ∀ (Q : Poly K 4) (B : ℝ), geoForm 3 Q → 2 ≤ B →
      s*B^d ≤ coeffHeight Q → covering Q (M*B) (D*B^(β+η)) := by
  obtain ⟨A,auxiliary⟩ := aux K η hη
  let α := Real.sqrt 3 / 2
  let w := -1/(6*Real.sqrt 3)
  have hw : w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have mpos := zero_lt_one.trans_le hM
  let E := M^α*s^w
  have ep : 0 < E := mul_pos (Real.rpow_pos_of_pos mpos _) (Real.rpow_pos_of_pos hs _)
  let A' := max 1 A
  have ap : 0 < A' := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨A'*M^η*(1+E),by positivity,?_⟩
  intro Q B geo hB high
  have unit : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le unit
  have hp : 0 < coeffHeight Q := Height.mulHeight_pos _
  obtain ⟨m,G,bound,rest⟩ := (auxiliary (M*B) (hB.trans (le_mul_of_one_le_left bp.le hM))).1 Q geo
  change (m:ℝ) ≤ A*(M*B)^η*(1+(M*B)^α*(coeffHeight Q)^w) at bound
  have term : (M*B)^α*(coeffHeight Q)^w ≤ E*B^β := calc
    _ ≤ (M*B)^α*(s*B^d)^w := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (mul_pos hs (Real.rpow_pos_of_pos bp _)) high hw) (by positivity)
    _ = E*B^(α+d*w) := by
      rw [Real.mul_rpow mpos.le bp.le,Real.mul_rpow hs.le (Real.rpow_nonneg bp.le _),← Real.rpow_mul bp.le,
        Real.rpow_add bp]
      dsimp [E]; ring
    _ ≤ E*B^β := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit exponent) ep.le
  have bracket : 1+(M*B)^α*(coeffHeight Q)^w ≤ (1+E)*B^β := by
    linarith [Real.one_le_rpow unit hβ]
  refine ⟨m,G,bound.trans ?_,rest⟩
  calc
    _ ≤ A'*(M*B)^η*((1+E)*B^β) := mul_le_mul
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) bracket (by positivity) (by positivity)
    _ = _ := by rw [Real.mul_rpow mpos.le bp.le,Real.rpow_add bp]; ring

theorem auxiliaryDegree_of_height (K : Type) [Field K] [NumberField K]
    (aux : Claim.surfaceAndConicCovers) (M s η : ℝ) (hM : 1 ≤ M) (hs : 0 < s) (hη : 0 < η) :
    ∃ D > (0:ℝ), ∀ (Q : Poly K 4) (B : ℝ), geoForm 3 Q → 2 ≤ B →
      s*B^(9-3*Real.sqrt 3) ≤ coeffHeight Q → covering Q (M*B) (D*B^(1/2+η:ℝ)) := by
  apply auxiliaryDegree_of_heightExponent K aux M s (9-3*Real.sqrt 3) (1/2) η hM hs hη (by norm_num)
  apply le_of_eq
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

/-- The auxiliary form cuts the translated cubic properly and vanishes
on the image of every integral zero in the original box. -/
theorem coarseAffine_auxiliary (aux : Claim.surfaceAndConicCovers) (K : Type) [Field K] [NumberField K]
    (ν c η : ℝ) (threshold : 6-3*Real.sqrt 3 < ν) (hc : 0 < c) (hη : 0 < η) :
    ∃ D > (0:ℝ), ∀ (f : Poly K 3) (B : ℝ), 2 ≤ B → f.totalDegree = 3 → smoothTop f →
      c*B^ν ≤ coeffHeight (homogeneousComponent 3 f) →
      ∃ (l : K) (a : Vec K 3) (m : ℕ) (P : Poly K 4), l ≠ 0 ∧ (m:ℝ) ≤ D*B^(1/2+η:ℝ) ∧
        P.IsHomogeneous m ∧ ¬ affineCubicClosure f l a ∣ P ∧
        ∀ x ∈ zeroBox f B, eval (dilationVector a x l) P = 0 := by
  obtain ⟨M,hM,s,hs,choose⟩ := affineSlice_dilation K ν c threshold hc
  obtain ⟨D,hD,cover⟩ := auxiliaryDegree_of_height K aux M s η hM hs hη
  refine ⟨D,hD,?_⟩
  intro f B hB deg smooth high
  obtain ⟨l,nl,a,height,points⟩ := choose f B hB deg high
  have geo := affineCubicClosure_geo deg smooth l nl a
  obtain ⟨m,P,bound,hom,proper,van⟩ := cover _ B geo hB height
  refine ⟨l,a,m,P,nl,bound,hom,proper,?_⟩
  intro x hx
  apply (dilationPoint_mem_iff nl hom).mp (van ⟨(dilationPoint_mem_iff nl geo.1).mpr ?_,points x hx.1⟩)
  exact (affineCubicClosure_point f deg l a x).trans (by rw [hx.2,mul_zero])

end DimensionGrowth
