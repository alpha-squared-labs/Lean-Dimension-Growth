/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankOneConics
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.InvariantMinimumCoordinates
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankTwo

/-! The original integer points on the smooth affine conic fibres.
The product of the square root of the first minimum and the second
minimum pays for the short plane in the global summation. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem binaryBasis_expansion {k : Type} [Field k] {n : ℕ} {D : Submodule k (Vec k n)}
    (b : Basis (Fin 2) k D) (w : D) :
    w = b.equivFun w 0 • b 0+b.equivFun w 1 • b 1 := by
  simpa only [Fin.sum_univ_two] using (b.sum_equivFun w).symm

/-- One minimum frame works for every fibre of the invariant cubic.
Outside its quadratic critical equation, BCK gives the square-root
saving in the smaller original width B/μ₁. -/
theorem invariantBinary_smoothFibreCount_of_curves (curvesIn : CurveCountingInput) (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (A η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Submodule K (Vec K n)), finrank K D = 2 →
      ∃ b : Basis (Fin 2) K D, ∀ (F : Poly K n) (a : Vec K n) (L : D →ₗ[K] Vec K n)
        (x : Vec K n) (B : ℝ), 2 ≤ B → relMinimum D 1 ≤ A*B → a ≠ 0 →
        (∀ w : D, a ⬝ᵥ (w:Vec K n) = 0) → (∀ w : D, polar F w = linForm a*linForm (L w)) →
        x ∈ zeroBox F B → a ⬝ᵥ x ≠ 0 → eval x (invariantBinaryLevelQuadric L (b 0) (b 1)) ≠ 0 →
        CardBound {z ∈ zeroBox F B | D.mkQ z = D.mkQ x} (C*Real.sqrt (B/relMinimum D 1)*B^η) := by
  classical
  let R := (2:ℝ)^finrank ℚ K
  have oneR : 1 ≤ R := one_le_pow₀ (by norm_num)
  obtain ⟨h,hh,frames⟩ := minimumPlane_integralCoordinates lattice K n
  obtain ⟨c,pc,conics⟩ := smoothBinaryConic_affineCount_of_curves curvesIn K η hη
  let M := max (h*R) (2*A)
  have hM : h*R ≤ M := le_max_left ..
  have aM : 2*A ≤ M := le_max_right ..
  have oneM := (one_le_mul_of_one_le_of_one_le hh oneR).trans hM
  have mp := zero_lt_one.trans_le oneM
  refine ⟨c*Real.sqrt M*M^η,by positivity,?_⟩
  intro D rank
  obtain ⟨b,bounds⟩ := frames D rank
  refine ⟨b,?_⟩
  intro F a L x B big first na sub factor orig off nz
  let p := relMinimum D 1
  have hp : 1 ≤ p := relMinimum_one_le D (by decide) (by omega)
  have pp := zero_lt_one.trans_le hp
  have unit : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le unit
  let T := M*(B/p)
  have enough : 2 ≤ T := by
    rw [show T = (M*B)/p by dsimp only [T]; ring]
    apply (le_div_iff₀ pp).mpr
    calc
      2*p ≤ 2*(A*B) := mul_le_mul_of_nonneg_left first (by norm_num)
      _ = (2*A)*B := (mul_assoc ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right aM bp.le
  obtain ⟨s,fit⟩ := bounds (R*B) (one_le_mul_of_one_le_of_one_le oneR unit)
  let q := invariantBinaryCoefficients L (b 0) (b 1) x
  have level : binaryCriticalLevel q ≠ 0 := by
    rw [show q = _ from rfl,invariantBinaryLevelQuadric_value]
    exact mul_ne_zero (by norm_num) nz
  let q' := scaleBinaryCoordinates (s:K) q
  have level' : binaryCriticalLevel q' ≠ 0 := by
    rw [show q' = _ from rfl,scaleBinaryCoordinates_level]
    exact mul_ne_zero (pow_ne_zero _ s.ne_zero) level
  have pts := conics q' T enough level'
  let S := {z ∈ zeroBox F B | D.mkQ z = D.mkQ x}
  let coord (z : Vec K n) : Vec K 2 := if hz : z-x ∈ D then (s:K) • b.equivFun ⟨z-x,hz⟩ else 0
  have dif (z) (hz : z ∈ S) : z-x ∈ D := (Submodule.Quotient.mk_eq_zero D).mp
    ((D.mkQ.map_sub z x).trans (sub_eq_zero.mpr hz.2))
  have maps : Set.MapsTo coord S (zeroBox (affineBinaryPolynomial q') T) := by
    intro z hz
    let w : D := ⟨z-x,dif z hz⟩
    have image : coord z = (s:K) • b.equivFun w := dite_eq_left (dif z hz)
    have box := fit w (integralDifference_mem bp.le hz.1.1 orig.1)
    have wide : h*(R*B)/relMinimum D 1 ≤ T := by
      rw [show h*(R*B)/relMinimum D 1 = (h*R)*(B/p) by dsimp only [p]; ring]
      exact mul_le_mul_of_nonneg_right hM (div_nonneg bp.le pp.le)
    rw [image]
    refine ⟨⟨box.1,fun i v ↦ (box.2 i v).trans wide⟩,?_⟩
    have exp := congrArg Subtype.val (binaryBasis_expansion b w)
    have val := invariantBinary_fibreEquation F D a L na sub factor (b 0) (b 1) x (b.equivFun w 0) (b.equivFun w 1)
    change z-x = b.equivFun w 0 • (b 0:Vec K n) + b.equivFun w 1 • (b 1:Vec K n) at exp
    rw [← exp,add_sub_cancel,hz.1.2,orig.2,sub_zero,mul_zero] at val
    have root : affineBinaryValue q (b.equivFun w 0) (b.equivFun w 1) = 0 := (mul_eq_zero.mp val.symm).resolve_left off
    rw [affineBinaryPolynomial_eval]
    change affineBinaryValue (scaleBinaryCoordinates (s:K) q) ((s:K)*b.equivFun w 0) ((s:K)*b.equivFun w 1) = 0
    rw [scaleBinaryCoordinates_value,root,mul_zero]
  have inj : S.InjOn coord := by
    intro z hz y hy same
    simp only [coord,dite_eq_left (dif z hz),dite_eq_left (dif y hy)] at same
    have w := b.equivFun.injective ((smul_right_injective _ s.ne_zero) same)
    exact sub_left_inj.mp (congrArg Subtype.val w)
  have upper : T ≤ M*B := mul_le_mul_of_nonneg_left (div_le_self bp.le hp) mp.le
  have cost : c*Real.sqrt T*T^η ≤ (c*Real.sqrt M*M^η)*Real.sqrt (B/p)*B^η := calc
    _ ≤ c*Real.sqrt T*(M*B)^η := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) upper hη.le)
      (mul_nonneg pc.le (Real.sqrt_nonneg _))
    _ = _ := by rw [Real.mul_rpow mp.le bp.le,show Real.sqrt T = Real.sqrt M*Real.sqrt (B/p) from Real.sqrt_mul mp.le _]; ring
  exact ⟨Set.Finite.of_injOn maps inj pts.1,(Nat.cast_le.mpr
    (Set.ncard_le_ncard_of_injOn coord maps inj pts.1)).trans (pts.2.trans cost)⟩

theorem invariantBinary_smoothFibreCount (pub : Claim.publishedCounting) (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (A η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Submodule K (Vec K n)), finrank K D = 2 →
      ∃ b : Basis (Fin 2) K D, ∀ (F : Poly K n) (a : Vec K n) (L : D →ₗ[K] Vec K n)
        (x : Vec K n) (B : ℝ), 2 ≤ B → relMinimum D 1 ≤ A*B → a ≠ 0 →
        (∀ w : D, a ⬝ᵥ (w:Vec K n) = 0) → (∀ w : D, polar F w = linForm a*linForm (L w)) →
        x ∈ zeroBox F B → a ⬝ᵥ x ≠ 0 → eval x (invariantBinaryLevelQuadric L (b 0) (b 1)) ≠ 0 →
        CardBound {z ∈ zeroBox F B | D.mkQ z = D.mkQ x} (C*Real.sqrt (B/relMinimum D 1)*B^η) :=
  invariantBinary_smoothFibreCount_of_curves (curveCountingInput_of_published pub) lattice K n A η hη

/-- Image-by-fibre summation for the square-root conic estimate. The
hypothesis √μ₁ μ₂ ≤ A √B cancels the remaining two successive minima. -/
theorem twoShortDirections_sqrtFibres (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 3 ≤ n)
    (A η e : ℝ) (hA : 1 ≤ A) (hη : 0 < η) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E D : Submodule K (Vec K n)) (B : ℝ) (S : Set (Vec K n)),
      geoForm 3 F → 2 ≤ B → coeffHeight F ≤ A*B^A → invariantSection F H E → shortFree F B →
      D ≤ E → finrank K D = 2 → relMinimum D 1 * relMinimum D 2 ≤ A*B →
      Real.sqrt (relMinimum D 1)*relMinimum D 2 ≤ A*Real.sqrt B →
      S ⊆ {x | x ∉ H ∧ x ∈ zeroBox F B} →
      (∀ x ∈ S, CardBound {z ∈ S | D.mkQ z = D.mkQ x} (e*Real.sqrt (B/relMinimum D 1)*B^(η/2))) →
      CardBound S (C*B^((n:ℝ)-2+η)) := by
  classical
  obtain ⟨c,pc,images⟩ := twoShortDirections_quotientImages lattice flag K n hn A (η/2) hA (by positivity)
  obtain ⟨k,hk,minima⟩ := lattice K n
  have pk := zero_lt_one.trans_le hk
  have pa := zero_lt_one.trans_le hA
  refine ⟨c*(k*A)*e,by positivity,?_⟩
  intro F H E D B S cubic big coeff inv free sub rank prod short on fibres
  have bp : 0 < B := by linarith
  let p := relMinimum D 1
  let q := relMinimum D 2
  have hp : 1 ≤ p := relMinimum_one_le D (by decide) (by omega)
  have pp := zero_lt_one.trans_le hp
  have qp : 0 < q := zero_lt_one.trans_le (relMinimum_one_le D (by decide) (rank.ge))
  have imageBound := (images F H E D B cubic big coeff inv free sub rank prod).subset (Set.image_mono on)
  let I := D.mkQ '' S
  let piece (y : I) := {z ∈ S | D.mkQ z = y.val}
  have total : CardBound S ((c*planeHeight D*B^((n:ℝ)-3+η/2))*(e*Real.sqrt (B/p)*B^(η/2))) := by
    refine cardBound_of_set_cover imageBound S piece (fun z hz ↦
      ⟨⟨D.mkQ z,Set.mem_image_of_mem D.mkQ hz⟩,hz,rfl⟩) (by positivity) ?_
    rintro ⟨_,x,hx,rfl⟩
    exact fibres x hx
  have height := (minima D).1
  rw [rank] at height
  simp only [Fin.prod_univ_two] at height
  change planeHeight D ≤ k*(p*q) at height
  have product : planeHeight D*Real.sqrt (B/p) ≤ (k*A)*B := calc
    _ ≤ (k*(p*q))*Real.sqrt (B/p) := mul_le_mul_of_nonneg_right height (Real.sqrt_nonneg _)
    _ = k*Real.sqrt B*(Real.sqrt p*q) := by
      rw [Real.sqrt_div bp.le]
      field_simp [(Real.sqrt_pos.mpr pp).ne']
      nlinarith [Real.mul_self_sqrt pp.le]
    _ ≤ k*Real.sqrt B*(A*Real.sqrt B) := mul_le_mul_of_nonneg_left short (by positivity)
    _ = _ := by rw [show k*Real.sqrt B*(A*Real.sqrt B) = (k*A)*(Real.sqrt B*Real.sqrt B) by ring,
      Real.mul_self_sqrt bp.le]
  apply total.weaken
  calc
    _ = c*e*(planeHeight D*Real.sqrt (B/p))*(B^((n:ℝ)-3+η/2)*B^(η/2)) := by ring
    _ ≤ c*e*((k*A)*B)*(B^((n:ℝ)-3+η/2)*B^(η/2)) := by gcongr
    _ = (c*(k*A)*e)*(B^((n:ℝ)-3+η/2)*B^(η/2)*B) := by ring
    _ = _ := by
      rw [← Real.rpow_add bp,← Real.rpow_add_one bp.ne']
      congr 2
      ring

end DimensionGrowth
