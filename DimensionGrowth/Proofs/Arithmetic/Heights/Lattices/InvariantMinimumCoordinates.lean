/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantPlaneDifferences
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.TransverseFlagWidths
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection

/-! Simultaneously integral coordinates of all actual points of a
short plane in one minimum frame. The scalar is common to the whole
box, which permits an affine conic equation to be transported intact. -/

public noncomputable section
open Module Matrix MvPolynomial NumberField
namespace DimensionGrowth

private theorem planarMinor_width {K : Type} [Field K] [NumberField K] {n : ℕ} {b v : Vec K n}
    {P T : ℝ} (hP : 0 ≤ P) (hT : 0 ≤ T) (hb : b ∈ integralBox K n P) (hv : v ∈ integralBox K n T)
    (j : Fin 2 → Fin n) :
    integralWidth (b (j 0)*v (j 1)-b (j 1)*v (j 0)) (2^finrank ℚ K*P*T) := by
  let A : Matrix (Fin 2) (Fin 2) K := Matrix.of ![b ∘ j,v ∘ j]
  let W : Vec ℝ 2 := ![P,T]
  have positive (i : Fin 2) : 0 ≤ W i := by fin_cases i <;> assumption
  have widths (i s : Fin 2) : integralWidth (A i s) (W i) := by
    fin_cases i
    · exact ⟨hb.1 _,hb.2 _⟩
    · exact ⟨hv.1 _,hv.2 _⟩
  have est := integralDet_rowWidths A W positive widths
  simpa [A,W,Matrix.det_fin_two,Fin.prod_univ_two,mul_assoc] using est

/-- One scalar puts all affine difference coordinates in the same
integral box of relative width O(B/μ₁). The projective height estimate
uses the full table of products of *all* point coordinates with the
same Plücker vector, before balancing the entire table of coordinates. -/
theorem minimumPlane_integralCoordinates (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (D : Submodule K (Vec K n)), finrank K D = 2 →
      ∃ b : Basis (Fin 2) K D, ∀ B ≥ (1:ℝ), ∃ s : Kˣ,
        ∀ w : D, (w:Vec K n) ∈ integralBox K n B →
          (s:K) • b.equivFun w ∈ integralBox K 2 (C*B/relMinimum D 1) := by
  classical
  let R := (2:ℝ)^finrank ℚ K
  have oneR : 1 ≤ R := one_le_pow₀ (by norm_num)
  obtain ⟨a,ha,balanced⟩ := balancedIntegralEntries K
  obtain ⟨k,hk,minima⟩ := lattice K n
  let C := 2*R*k*a
  have oneC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) oneR) hk) ha
  refine ⟨C,oneC,?_⟩
  intro D rank
  obtain ⟨b₀,fit⟩ := relativeMinimumBasis D
  let b := b₀.reindex (finCongr rank)
  let p := relMinimum D 1
  let q := relMinimum D 2
  have hp : 1 ≤ p := relMinimum_one_le D (by decide) (by omega)
  have pq : p ≤ q := relMinimum_mono D (by decide) (by omega)
  have hq := hp.trans pq
  have ppos := zero_lt_one.trans_le hp
  have qpos := zero_lt_one.trans_le hq
  let m (i : Fin 2) := (b i : Vec K n)
  have fits (i : Fin 2) : m i ∈ integralBox K n (2*relMinimum D (i.val+1)) := by
    simpa only [m,b,Basis.reindex_apply,finCongr_symm,finCongr_apply,Fin.val_cast] using fit ((finCongr rank).symm i)
  have v0 := fits 0
  have v1 := fits 1
  have v0' : m 0 ∈ integralBox K n (2*q) := ⟨v0.1,fun i w ↦ (v0.2 i w).trans
    (mul_le_mul_of_nonneg_left pq (by norm_num))⟩
  change m 1 ∈ integralBox K n (2*q) at v1
  let A := Matrix.of m
  let M := rowMinor A
  obtain ⟨c,nc⟩ := some_minor_ne_zero A (b.linearIndependent.map' D.subtype D.ker_subtype)
  have nm : M ≠ 0 := fun zero ↦ nc (congrFun zero c)
  have plucker : Height.mulHeight M = planeHeight D := (planeHeight_eq_minors D b).symm
  have ratio := (minima D).2.1
  rw [rank] at ratio
  simp only [Fin.prod_univ_two] at ratio
  change p*q ≤ k*planeHeight D at ratio
  refine ⟨b,?_⟩
  intro B unit
  have bp := zero_lt_one.trans_le unit
  let S := {x : Vec K n | x ∈ D ∧ x ∈ integralBox K n B}
  have finite : S.Finite := (zeroBox_finite (0 : Poly K n) B unit).subset (fun x hx ↦ ⟨hx.2,by simp⟩)
  let := finite.fintype
  let z (i : S × Fin 2) := b.equivFun (⟨i.1.val,i.1.property.1⟩ : D) i.2
  let T := R*B*(2*q)
  have oneT : 1 ≤ T := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le oneR unit)
    (one_le_mul_of_one_le_of_one_le (by norm_num) hq)
  have products (i : (S × Fin 2) × (Fin 2 → Fin n)) : integralWidth (z i.1*M i.2) T := by
    obtain ⟨⟨x,t⟩,j⟩ := i
    let w : D := ⟨x.val,x.property.1⟩
    have expand (l : Fin n) : (b.equivFun w 0)*m 0 l+(b.equivFun w 1)*m 1 l = x.val l := by
      have h := congrArg (fun y : D ↦ (y:Vec K n) l) (b.sum_equivFun w)
      simpa only [Fin.sum_univ_two,Submodule.coe_add,Pi.add_apply,Submodule.coe_smul_of_tower,
        Pi.smul_apply,smul_eq_mul] using h
    have det : M j = m 0 (j 0)*m 1 (j 1)-m 0 (j 1)*m 1 (j 0) := by simp [M,rowMinor,A,Matrix.det_fin_two]
    fin_cases t
    · have eq : z (x,0)*M j = x.val (j 0)*m 1 (j 1)-x.val (j 1)*m 1 (j 0) := by
        rw [det,← expand (j 0),← expand (j 1)]
        change b.equivFun w 0*_ = _
        ring
      change integralWidth (z (x,0)*M j) T
      rw [eq]
      exact planarMinor_width bp.le (by positivity) x.property.2 v1 j
    · have eq : z (x,1)*M j = m 0 (j 0)*x.val (j 1)-m 0 (j 1)*x.val (j 0) := by
        rw [det,← expand (j 0),← expand (j 1)]
        change b.equivFun w 1*_ = _
        ring
      change integralWidth (z (x,1)*M j) T
      rw [eq]
      convert planarMinor_width (by positivity) bp.le v0' x.property.2 j using 1
      dsimp only [T,R]; ring
  have numerical : 0 ≤ C*B/p := div_nonneg (mul_nonneg (zero_le_one.trans oneC) bp.le) ppos.le
  by_cases zero : z = 0
  · refine ⟨1,fun w hw ↦ ?_⟩
    have eq : b.equivFun w = 0 := funext fun i ↦ congrFun zero (⟨w.val,w.property,hw⟩,i)
    simp only [Units.val_one,one_smul,eq]
    exact ⟨fun _ ↦ isIntegral_zero,fun i v ↦ by simpa [zero_pow finrank_pos.ne'] using numerical⟩
  have table := height_of_integralWidth (fun i : (S × Fin 2) × (Fin 2 → Fin n) ↦ z i.1*M i.2) oneT products
  rw [Height.mulHeight_fun_mul_eq zero nm,plucker] at table
  have jp : 0 < planeHeight D := Height.mulHeight_pos _
  have bound : a*Height.mulHeight z ≤ C*B/p := by
    apply (le_div_iff₀ ppos).mpr
    apply (mul_le_mul_iff_left₀ jp).mp
    apply (mul_le_mul_iff_left₀ qpos).mp
    calc
      _ = (a*(p*q))*(Height.mulHeight z*planeHeight D) := by ring
      _ ≤ (a*(k*planeHeight D))*T := mul_le_mul (mul_le_mul_of_nonneg_left ratio (zero_le_one.trans ha))
        table (mul_nonneg (Height.mulHeight_pos _).le jp.le) (by positivity)
      _ = _ := by dsimp only [C,T]; ring
  obtain ⟨s,models⟩ := balanced _ z
  refine ⟨s,fun w hw ↦ ?_⟩
  have each (i : Fin 2) := models (⟨w.val,w.property,hw⟩,i)
  exact ⟨fun i ↦ (each i).1,fun i v ↦ ((each i).2 v).trans bound⟩

end DimensionGrowth
