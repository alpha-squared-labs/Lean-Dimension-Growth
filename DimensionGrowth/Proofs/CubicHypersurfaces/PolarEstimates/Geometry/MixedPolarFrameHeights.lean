/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameMonomials
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Mixed polars of a homogeneous form of fixed degree on an integral
frame. Each occurrence of a direction contributes its own width.
The directions may be repeated. -/

public noncomputable section
open Module Matrix MvPolynomial NumberField
namespace DimensionGrowth

private def axisExponent {s : ℕ} (l : List (Fin s)) : Fin s →₀ ℕ :=
  (l.map fun i ↦ Finsupp.single i 1).sum

private def mixedValue {k : Type} [Field k] {n s : ℕ} (v : Fin s → Vec k n) :
    List (Fin s) → Poly k n → k
  | [], F => eval 0 F
  | i :: l, F => mixedValue v l (polar F (v i))

private theorem polar_const_smul {k : Type} [Field k] {n : ℕ} (a : k) (F : Poly k n) (v : Vec k n) :
    polar (a • F) v=a • polar F v := by
  simp only [polar,smul_eq_C_mul,pderiv_C_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm ..

private theorem mixedValue_smul {k : Type} [Field k] {n s : ℕ} (v : Fin s → Vec k n) (l : List (Fin s))
    (a : k) (F : Poly k n) : mixedValue v l (a • F)=a*mixedValue v l F := by
  induction l generalizing F with
  | nil => simp [mixedValue,smul_eq_C_mul]
  | cons i l ih => simpa only [mixedValue,polar_const_smul] using ih (polar F (v i))

private theorem mixedAxis_ne_zero {k : Type} [Field k] [CharZero k] {s : ℕ}
    (l : List (Fin s)) (G : Poly k s) (nz : G.coeff (axisExponent l)≠0) :
    mixedValue (fun i : Fin s ↦ Pi.single i (1:k)) l G≠0 := by
  induction l generalizing G with
  | nil => simpa [mixedValue,axisExponent,eval_zero,constantCoeff_eq] using nz
  | cons i l ih =>
    apply ih
    rw [show polar G (Pi.single i (1:k))=pderiv i G by simp [polar,Pi.single_apply,ite_smul],coeff_pderiv]
    apply mul_ne_zero
    · simpa [axisExponent,add_comm] using nz
    · exact_mod_cast Nat.succ_ne_zero ((axisExponent l) i)

private theorem mixedCofactor_value {k : Type} [Field k] {n s : ℕ}
    (A : Matrix (Fin s) (Fin n) k) (c : Fin s → Fin n) (l : List (Fin s)) (G : Poly k s) :
    mixedValue (frameCofactorLift A c) l (linearPullback A.mulVecLin G) =
      (rowMinor A c)^l.length * mixedValue (fun i : Fin s ↦ Pi.single i (1:k)) l G := by
  induction l generalizing G with
  | nil => simp only [mixedValue,eval_linearPullback,map_zero,List.length_nil,pow_zero,one_mul]
  | cons i l ih =>
    let δ := rowMinor A c
    let e : Vec k s := Pi.single i 1
    have scale : polar G (δ • e) = δ • polar G e := by
      simp only [polar,Finset.smul_sum,smul_smul,Pi.smul_apply,smul_eq_mul]
    change mixedValue _ l (polar (linearPullback A.mulVecLin G) _) = δ^(l.length+1)*mixedValue _ l (polar G e)
    rw [polar_linearPullback,frameCofactorLift_image,scale,ih,mixedValue_smul,pow_succ,mul_assoc]

private theorem boundedPolar_coefficients (K : Type) [Field K] [NumberField K] (n d : ℕ) :
    ∃ C≥(1:ℝ), ∀ (F : Poly K n) (x : Vec K n) (E U : ℝ), 0≤E → 0≤U → F.totalDegree≤d →
      largeCoefficients F E → x∈integralBox K n U → largeCoefficients (polar F x) (C*E*U) := by
  classical
  let r := finrank ℚ K
  let root (a : ℝ) := a^((r:ℝ)⁻¹)
  let c : ℝ := n*d
  refine ⟨max 1 (c^r),le_max_left ..,?_⟩
  intro F x E U ep up deg coeff box a _
  have deriv (i : Fin n) : HouseBound ((pderiv i F).coeff a) (root E*d) := by
    by_cases zero : (pderiv i F).coeff a=0
    · rw [zero]
      exact ⟨isIntegral_zero, fun v ↦ by rw [map_zero]; exact mul_nonneg (Real.rpow_nonneg ep _) (Nat.cast_nonneg _)⟩
    rw [coeff_pderiv] at zero ⊢
    have on := mem_support_iff.mpr (left_ne_zero_of_mul zero)
    have degree := (le_degreeOf_of_mem_support i on).trans ((degreeOf_le_totalDegree F i).trans deg)
    have index : a i+1≤d := by simpa using degree
    have size := (HouseBound.natCast (K:=K) (a i+1)).mono (show ((a i+1:ℕ):ℝ)≤d by exact_mod_cast index)
    simpa only [Nat.cast_add,Nat.cast_one] using (houseBound_of_relativeWidth ep (coeff _ on)).mul size
  have vSize (i : Fin n) : HouseBound (x i) (root U) := houseBound_of_relativeWidth up ⟨box.1 i,box.2 i⟩
  have total := HouseBound.sum_const Finset.univ (fun i _ ↦ (vSize i).mul (deriv i))
  have h : HouseBound ((polar F x).coeff a) (c*root E*root U) := by
    simp only [polar,coeff_sum,AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,smul_eq_mul,
      Finset.card_univ,Fintype.card_fin] at total ⊢
    convert total using 1
    dsimp only [c]
    ring
  have power (z : ℝ) (hz : 0≤z) : (root z)^r=z := Real.rpow_inv_natCast_pow hz finrank_pos.ne'
  obtain ⟨integral,bound⟩ := h.relativeWidth
  refine ⟨integral,fun v ↦ (bound v).trans ?_⟩
  change (c*root E*root U)^r≤_
  rw [mul_pow,mul_pow,power E ep,power U up]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) ep) up

/-- The exponent records the number of times each coordinate occurs.
Testing this coefficient in the quotient on every maximal minor gives
a width estimate with the same power of the Plücker height, including
at nonarchimedean places. -/
theorem mixedCofactor_height (K : Type) [Field K] [NumberField K] (n s d : ℕ) :
    ∃ C≥(1:ℝ), ∀ (U : Submodule K (Vec K n)) (basis : Basis (Fin s) K U) (L : Vec ℝ s),
      (∀ i, 1≤L i) → (∀ i, (basis i : Vec K n)∈integralBox K n (L i)) →
      ∀ (G : Poly K s) (l : List (Fin s)), l.length=d → G.IsHomogeneous d →
      G.coeff ((l.map fun i ↦ Finsupp.single i 1).sum)≠0 →
      let A := Matrix.of (fun i ↦ (basis i : Vec K n))
      planeHeight U^d ≤ C*coeffHeight (linearPullback A.mulVecLin G)*(l.map (cofactorWidth L)).prod := by
  classical
  obtain ⟨c,hc,step⟩ := boundedPolar_coefficients K n d
  obtain ⟨a,ha,balance⟩ := cubicFrame_balanceCoefficients K
  let T := max 1 (((s*s.factorial:ℕ):ℝ)^finrank ℚ K)
  have hT : 1≤T := le_max_left ..
  let M := c*T
  have hM : 1≤M := one_le_mul_of_one_le_of_one_le hc hT
  refine ⟨M^d*a,one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM) ha,?_⟩
  intro U basis L unit box G l len hom occurs A
  let F := linearPullback A.mulVecLin G
  let co := cofactorWidth L
  have hc₀ (i) : 1≤co i := Finset.one_le_prod₀ fun j _ ↦ unit j
  let E := a*coeffHeight F
  have eOne : 1≤E := one_le_mul_of_one_le_of_one_le ha (Height.one_le_mulHeight _)
  obtain ⟨t,scaled⟩ := balance n F
  have prodOne (w : List (Fin s)) : 1≤(w.map co).prod :=
    List.one_le_prod (fun z hz ↦ by obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz; exact hc₀ i)
  let α := (t:K)*mixedValue (fun i : Fin s ↦ Pi.single i (1:K)) l G
  have nz : α≠0 := mul_ne_zero t.ne_zero (mixedAxis_ne_zero l G occurs)
  have width (j : Fin s → Fin n) : integralWidth (α*(rowMinor A j)^d) (M^d*E*(l.map co).prod) := by
    let v := frameCofactorLift A j
    have lifts (i) : v i∈integralBox K n (T*co i) := by
      have bnd := frameCofactorLift_relativeBox A L unit box j i
      exact ⟨bnd.1,fun h p ↦ (bnd.2 h p).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans (hc₀ i)))⟩
    have iter (w : List (Fin s)) (P : Poly K n) (H : ℝ) (pos : 1≤H) (sz : w.length≤d)
        (pg : P.IsHomogeneous w.length) (bound : largeCoefficients P H) :
        integralWidth (mixedValue v w P) (M^w.length*H*(w.map co).prod) := by
      induction w generalizing P H with
      | nil =>
        simp only [mixedValue,eval_zero,constantCoeff_eq,List.length_nil,pow_zero,one_mul,List.map_nil,List.prod_nil,mul_one]
        by_cases z : P.coeff 0=0
        · rw [z]
          exact ⟨isIntegral_zero,fun place ↦ by simp [zero_pow finrank_pos.ne',zero_le_one.trans pos]⟩
        exact bound 0 (mem_support_iff.mpr z)
      | cons i w ih =>
        have pg' : P.IsHomogeneous (w.length+1) := pg
        have ph : (polar P (v i)).IsHomogeneous w.length := IsHomogeneous.sum _ _ _ (fun j _ ↦
          by rw [smul_eq_C_mul]; exact (show (pderiv j P).IsHomogeneous w.length from pg'.pderiv).C_mul _)
        have unitU := one_le_mul_of_one_le_of_one_le hT (hc₀ i)
        have next := step P (v i) H _ (zero_le_one.trans pos) (zero_le_one.trans unitU) (pg.totalDegree_le.trans sz) bound (lifts i)
        have ih' := ih _ _ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc pos) unitU)
          (by simp at sz; omega) ph next
        change integralWidth (mixedValue v w (polar P (v i))) (M^(w.length+1)*H*(co i*(w.map co).prod))
        rwa [show M^(w.length+1)*H*(co i*(w.map co).prod)=M^w.length*(c*H*(T*co i))*(w.map co).prod by
          rw [pow_succ]; dsimp only [M]; ring]
    have bound := iter l ((t:K) • F) E eOne len.le (by
      rw [len,smul_eq_C_mul]; exact (homogeneous_linearPullback A.mulVecLin hom).C_mul _) scaled
    rw [mixedValue_smul,show F=linearPullback A.mulVecLin G from rfl,mixedCofactor_value,len] at bound
    convert bound using 1
    dsimp only [α]
    ring
  have h := height_of_integralWidth _ (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM) eOne) (prodOne l)) width
  change Height.mulHeight (α • (rowMinor A)^d)≤_ at h
  rw [Height.mulHeight_smul_eq_mulHeight _ nz,Height.mulHeight_pow] at h
  rw [planeHeight_eq_minors U basis]
  change Height.mulHeight (rowMinor A)^d≤_
  simpa only [E,F,co,mul_assoc] using h

end DimensionGrowth
