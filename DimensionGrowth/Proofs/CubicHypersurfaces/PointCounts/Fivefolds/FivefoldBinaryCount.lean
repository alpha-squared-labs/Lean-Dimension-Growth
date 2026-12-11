/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.AffineBinaryConic
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldQuotientBox
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibilityGrid
import Mathlib.Algebra.MvPolynomial.Funext

/-! Regular binary fibres in the all-light case of the count for cones over cubic fivefolds. The five
parameter widths are multiplied before returning to the original box.
The exceptional equation is pulled back to the original nine coordinates. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

abbrev binaryFirstIndex (m : ℕ) : Fin (m+2) := Fin.natAdd m (0 : Fin 2)

abbrev binarySecondIndex (m : ℕ) : Fin (m+2) := Fin.natAdd m (1 : Fin 2)

variable {m : ℕ}

def binaryBlockBase {R : Type*} (σ : Equiv.Perm (Fin (m+2))) (x : Vec R (m+2)) : Vec R m :=
  fun i ↦ x (σ (i.castAdd 2))

def regularBinaryChart {K : Type} [Field K] (G : Poly K (m+2)) (σ : Equiv.Perm (Fin (m+2))) : Prop :=
  ∃ (E : Poly K (m+2)) (q : Vec K m → Vec K 6), E.totalDegree ≤ 21 ∧ ¬geometric G ∣ geometric E ∧
    ∀ x, eval x G = 0 → eval x E ≠ 0 →
      let z := q (binaryBlockBase σ x)
      z 0 ≠ 0 ∧ affineBinaryDiscriminant z ≠ 0 ∧ affineBinaryCritical z ≠ 0 ∧
        affineBinaryValue z (x (σ (binaryFirstIndex m))) (x (σ (binarySecondIndex m))) = 0

/-- Sum the regular conic count over all parameter tuples in their individual widths. -/
theorem regularBinaryChart_openCount (K : Type) [Field K] [NumberField K] (J η : ℝ)
    (hJ : 1 ≤ J) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (G E : Poly K (m+2)) (σ : Equiv.Perm (Fin (m+2))) (q : Vec K m → Vec K 6)
      (T : Vec ℝ (m+2)) (B : ℝ), 2 ≤ B → (∀ i, 1 ≤ T i ∧ T i ≤ B^J) →
      (∀ x, eval x G = 0 → eval x E ≠ 0 →
        let z := q (binaryBlockBase σ x)
        z 0 ≠ 0 ∧ affineBinaryDiscriminant z ≠ 0 ∧ affineBinaryCritical z ≠ 0 ∧
          affineBinaryValue z (x (σ (binaryFirstIndex m))) (x (σ (binarySecondIndex m))) = 0) →
      CardBound {x ∈ rectBox T | eval x G = 0 ∧ eval x E ≠ 0}
        (C*B^η*∏ i : Fin m, T (σ (i.castAdd 2))) := by
  classical
  have jp := zero_lt_one.trans_le hJ
  obtain ⟨C,hC,conic⟩ := regularBinaryConic_boxCount K (η/J) (div_pos hη jp)
  let c := (3:ℝ)^finrank ℚ K
  have cp : 0 < c := by dsimp [c]; positivity
  refine ⟨c^m*C,by positivity,?_⟩
  intro G E σ q T B hb sides good
  let U := binaryBlockBase σ T
  let regular (z : Vec K m) := q z 0 ≠ 0 ∧ affineBinaryDiscriminant (q z) ≠ 0 ∧ affineBinaryCritical (q z) ≠ 0
  let I := {z ∈ rectBox (K := K) U | regular z}
  have grid := (rectangularIntegralGrid K U (fun j ↦ (sides _).1)).1
  have idx : CardBound I (c^m*∏ j, U j) := grid.subset fun _ h ↦ h.1
  have bp : 0 < B := by linarith
  have large : 2 ≤ B^J := hb.trans ((Real.rpow_one B).symm.le.trans (Real.rpow_le_rpow_of_exponent_le
    (by linarith) hJ))
  let join (y : Vec K m) (z : Vec K 2) : Vec K (m+2) := (Fin.append y z) ∘ σ.symm
  let pts (y : I) := join y.val '' zeroBox (affineBinaryPolynomial (q y.val)) (B^J)
  let S := {x ∈ rectBox T | eval x G = 0 ∧ eval x E ≠ 0}
  have cover (x) (hx : x ∈ S) : ∃ y : I, x ∈ pts y := by
    let y := binaryBlockBase σ x
    let z (i : Fin 2) := x (σ (Fin.natAdd m i))
    obtain ⟨ha,hd,hm,eq⟩ := good x hx.2.1 hx.2.2
    refine ⟨⟨y,fun i ↦ hx.1 _,ha,hd,hm⟩,z,⟨⟨fun i ↦ (hx.1 _).1,fun i v ↦ ((hx.1 _).2 v).trans (sides _).2⟩,
      (affineBinaryPolynomial_eval _ _).trans eq⟩,?_⟩
    have app : Fin.append y z = x ∘ σ := Fin.append_castAdd_natAdd (m := m) (n := 2) (f := x ∘ σ)
    funext i
    change Fin.append y z (σ.symm i) = x i
    rw [app,Function.comp_apply,Equiv.apply_symm_apply]
  have each (y : I) : CardBound (pts y) (C*B^η) := by
    obtain ⟨ha,hd,hm⟩ := y.property.2
    have h := conic (q y.val) (B^J) large ha hd hm
    rw [← Real.rpow_mul bp.le,show J*(η/J) = η by field_simp] at h
    exact ⟨h.1.image _,(Nat.cast_le.mpr (Set.ncard_image_le h.1)).trans h.2⟩
  exact (cardBound_of_set_cover idx S pts cover (by positivity) each).weaken (le_of_eq (by dsimp [U,binaryBlockBase]; ring))

def fivefoldRegularBinaryFamily {K : Type} [Field K] [NumberField K] (A : ℝ) : Family K 9 :=
  fun F B ↦ coeffHeight F ≤ B^(19/25:ℝ) ∧
    ∃ (G : Poly K 7) (w : Vec ℝ 7) (L : Vec K 9 →ₗ[K] Vec K 7), Function.Surjective L ∧
      (∀ x, eval x F = eval (L x) G) ∧ (∀ i, 0 ≤ w i ∧ w i ≤ 1/2) ∧
      B ≤ relMinimum (LinearMap.ker L) 1 ∧
      (∀ R ≥ (1:ℝ), L '' integralBox K 9 R ⊆ rectBox (fun i ↦ A*R*(A*coeffHeight F)^(w i))) ∧
      regularBinaryChart G (Tuple.sort w)

theorem fivefoldRankTwo_regularBinaryCount (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (K : Type) [Field K] [NumberField K] (A : ℝ) (hA : 1 < A) :
    withEpsilon K 9 (fivefoldRegularBinaryFamily A) := by
  intro η hη
  let idCoord := LinearEquiv.refl K (Vec K 9)
  obtain ⟨M,hM,transfer⟩ := projectiveBoxInCoordinates idCoord
  obtain ⟨J,hJ,cap⟩ := constant_times_power_bound (A*M*A) 2
  obtain ⟨C,hC,openCount⟩ := regularBinaryChart_openCount K J η hJ hη
  obtain ⟨N,hN,cut⟩ := quotientIntersectionBox_degree boxes K 9 21 (by decide)
  obtain ⟨U,hU,fibre⟩ := longVertexFibreBounds lattice K 9
  have ap := zero_lt_one.trans hA
  have mp := zero_lt_one.trans_le hM
  let c := C*((A*M)^5*A^(5/2:ℝ))*(U*M^2)
  have cp : 0 < c := by dsimp [c]; positivity
  refine ⟨N*M^7+c,by positivity,?_⟩
  rintro F geo B hb ⟨low,G,w,L,sur,values,weights,long,frame,chart⟩
  obtain ⟨E,q,dE,proper,regular⟩ := chart
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let H := A*coeffHeight F
  let V := A*(M*B)
  let T (i : Fin 7) := V*H^(w i)
  have ho : 1 ≤ H := one_le_mul_of_one_le_of_one_le hA.le (Height.one_le_mulHeight _)
  have vo : 1 ≤ V := one_le_mul_of_one_le_of_one_le hA.le (one_le_mul_of_one_le_of_one_le hM bo)
  have vp := zero_lt_one.trans_le vo
  have upper : coeffHeight F ≤ B := low.trans ((Real.rpow_le_rpow_of_exponent_le bo
    (by norm_num : (19/25:ℝ) ≤ 1)).trans_eq (Real.rpow_one B))
  have sides (i) : 1 ≤ T i ∧ T i ≤ B^J := by
    refine ⟨one_le_mul_of_one_le_of_one_le vo (Real.one_le_rpow ho (weights i).1),?_⟩
    calc
      _ ≤ V*H := mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le ho
        ((weights i).2.trans (by norm_num))).trans_eq (Real.rpow_one H)) vp.le
      _ ≤ V*(A*B) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left upper ap.le) vp.le
      _ = (A*M*A)*B^(2:ℝ) := by norm_num [V]; ring
      _ ≤ _ := cap B hb
  let σ := Tuple.sort w
  have volume : (∏ i : Fin 5, T (σ (i.castAdd 2))) ≤ ((A*M)^5*A^(5/2:ℝ))*B^7 := calc
    _ ≤ ∏ _ : Fin 5, V*H^(1/2:ℝ) := Finset.prod_le_prod₀ (fun i _ ↦ zero_le_one.trans (sides _).1)
      (fun i _ ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ho (weights _).2) vp.le)
    _ = V^5*(A^(5/2:ℝ)*(coeffHeight F)^(5/2:ℝ)) := by
      rw [Fin.prod_const,mul_pow,← Real.rpow_natCast (H^(1/2:ℝ)) 5,← Real.rpow_mul (zero_le_one.trans ho)]
      change V^5*H^((1/2:ℝ)*5) = _
      rw [show (1/2:ℝ)*5 = 5/2 by norm_num,show H = A*coeffHeight F from rfl,
        Real.mul_rpow ap.le (show 0 ≤ coeffHeight F from (Height.mulHeight_pos _).le)]
    _ ≤ V^5*(A^(5/2:ℝ)*B^(2:ℝ)) := by
      gcongr
      calc
        _ ≤ (B^(19/25:ℝ))^(5/2:ℝ) := Real.rpow_le_rpow (Height.mulHeight_pos _).le low (by norm_num)
        _ = B^((19/25:ℝ)*(5/2)) := (Real.rpow_mul bp.le ..).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le bo (by norm_num)
    _ = _ := by norm_num [V]; ring
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have unit := one_le_mul_of_one_le_of_one_le hM bo
  have closed := cut 7 L F G E sur values geo dE proper (M*B) unit
  have opened := openCount G E σ q T B hb sides regular
  have raw := quotientBox_by_fibres F G E L sur values (frame (M*B) unit) closed opened
    (by positivity : 0 ≤ U*M^2) (fun z ↦ by simpa using fibre _ 0 2 (by omega) z M B hM bo long)
  have idForm : linearPullback idCoord.toLinearMap F = F := MvPolynomial.funext fun x ↦ eval_linearPullback _ x F
  have proj := transfer F geo.1 B bo
  rw [idForm] at proj
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr proj).trans (raw.2.trans ?_)⟩
  norm_num only [Nat.cast_ofNat,show (9:ℝ)-2 = 7 by norm_num,Real.rpow_ofNat]
  rw [add_mul]
  apply add_le_add
  · rw [mul_pow,← mul_assoc,← Real.rpow_natCast B 7]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo (by push_cast; linarith)) (by positivity)
  · calc
      _ ≤ (C*B^η*(((A*M)^5*A^(5/2:ℝ))*B^7))*(U*M^2) := by gcongr
      _ = c*B^(7+η) := by rw [Real.rpow_add bp,Real.rpow_ofNat]; dsimp [c]; ring

end DimensionGrowth
