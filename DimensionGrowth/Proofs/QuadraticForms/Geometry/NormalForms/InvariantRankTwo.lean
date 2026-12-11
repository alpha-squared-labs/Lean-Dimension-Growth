/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantBinaryPolars
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.InvariantBinaryCoordinates
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankZeroExceptions
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The full nondegenerate binary block of `Claim.twoShortDirections` in the original
integral box over an arbitrary fixed number field. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Summation of O(B^(η/2)) integral points per occupied fibre after the
first use of DIVFLAG. The two minimum widths pay the single J_D
in the count of quotient images. -/
theorem twoShortDirections_smallFibres (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 3 ≤ n)
    (A η e : ℝ) (hA : 1 ≤ A) (hη : 0 < η) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E D : Submodule K (Vec K n)) (B : ℝ) (S : Set (Vec K n)),
      geoForm 3 F → 2 ≤ B → coeffHeight F ≤ A*B^A → invariantSection F H E → shortFree F B →
      D ≤ E → finrank K D = 2 → relMinimum D 1 * relMinimum D 2 ≤ A*B →
      S ⊆ {x | x ∉ H ∧ x ∈ zeroBox F B} →
      (∀ x ∈ S, CardBound {z ∈ S | D.mkQ z = D.mkQ x} (e*B^(η/2))) →
      CardBound S (C*B^((n:ℝ)-2+η)) := by
  classical
  obtain ⟨c,pc,images⟩ := twoShortDirections_quotientImages lattice flag K n hn A (η/2) hA (by positivity)
  obtain ⟨k,hk,minima⟩ := lattice K n
  have pk := zero_lt_one.trans_le hk
  have pa := zero_lt_one.trans_le hA
  refine ⟨c*(k*A)*e,by positivity,?_⟩
  intro F H E D B S cubic big coeff inv free sub rank prod on fibres
  have bp : 0 < B := by linarith
  have imageBound := (images F H E D B cubic big coeff inv free sub rank prod).subset (Set.image_mono on)
  let I := D.mkQ '' S
  let piece (q : I) := {z ∈ S | D.mkQ z = q.val}
  have total : CardBound S ((c*planeHeight D*B^((n:ℝ)-3+η/2))*(e*B^(η/2))) := by
    refine cardBound_of_set_cover imageBound S piece (fun z hz ↦
      ⟨⟨D.mkQ z,Set.mem_image_of_mem D.mkQ hz⟩,hz,rfl⟩) (by positivity) ?_
    rintro ⟨_,x,hx,rfl⟩
    exact fibres x hx
  have height := (minima D).1
  rw [rank] at height
  simp [Fin.prod_univ_succ] at height
  have bound : planeHeight D ≤ (k*A)*B := height.trans
    ((mul_le_mul_of_nonneg_left prod pk.le).trans_eq (mul_assoc ..).symm)
  apply total.weaken
  calc
    _ ≤ (c*((k*A)*B)*B^((n:ℝ)-3+η/2))*(e*B^(η/2)) := by gcongr
    _ = (c*(k*A)*e)*(B*B^((n:ℝ)-3+η/2)*B^(η/2)) := by ring
    _ = _ := by
      congr 1
      rw [mul_comm B,← Real.rpow_add_one bp.ne',← Real.rpow_add bp]
      congr 1
      ring

/-- A nonzero quadric has proper intersection with a geometrically
integral cubic, uniformly in its coefficients. -/
theorem cubicQuadric_zeroBox (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F Q : Poly K n) (B : ℝ), geoForm 3 F →
      Q.IsHomogeneous 2 → Q ≠ 0 → 1 ≤ B →
      CardBound {x ∈ zeroBox F B | eval x Q = 0} (C*B^((n:ℝ)-2)) := by
  obtain ⟨c,pc,count⟩ := intersectionBox_bound K n
  refine ⟨c,pc,?_⟩
  intro F Q B cubic hom nz unit
  let ι := algebraMap K (Alg K)
  have nonzero : geometric Q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective ι ι.injective)).mpr nz
  apply count B unit F Q cubic.2 cubic.1.totalDegree_le (hom.totalDegree_le.trans (by decide))
  intro dvd
  have dF := (cubic.1.map ι).totalDegree cubic.2.ne_zero
  have bound := (totalDegree_le_of_dvd_of_isDomain dvd nonzero).trans (hom.map ι).totalDegree_le
  change (geometric F).totalDegree = 3 at dF
  omega

/-- An actual origin gives integral coordinates from the original
box in its own quotient fibre. Away from the single quadratic critical
equation the translated binary norm level is nonzero, with O(B^η)
points uniformly in the fibre, the equation and the direction plane. -/
theorem invariantRankTwo_fibreCount (K : Type) [Field K] [NumberField K] (n : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (D : Submodule K (Vec K n)) (a : Vec K n) (L : D →ₗ[K] Vec K n)
      (j : Fin 2 → Fin n) (u v : D) (x : Vec K n) (B : ℝ), 2 ≤ B →
      (∀ w : D, w = (w:Vec K n) (j 0) • u + (w:Vec K n) (j 1) • v) → a ≠ 0 →
      (∀ w : D, a ⬝ᵥ (w:Vec K n) = 0) → (∀ w : D, polar F w = linForm a*linForm (L w)) →
      x ∈ zeroBox F B → a ⬝ᵥ x ≠ 0 →
      affineBinaryDiscriminant (invariantBinaryCoefficients L u v x) ≠ 0 →
      binaryCriticalLevel (invariantBinaryCoefficients L u v x) ≠ 0 →
      CardBound {z ∈ zeroBox F B | D.mkQ z = D.mkQ x} (C*B^η) := by
  let R := (2:ℝ)^finrank ℚ K
  have oneR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have posR := zero_lt_one.trans_le oneR
  obtain ⟨c,pc,count⟩ := regularBinaryConic_anyPivot_boxCount K η hη
  refine ⟨c*R^η,mul_pos pc (Real.rpow_pos_of_pos posR _),?_⟩
  intro F D a L j u v x B big rep na sub factor orig off disc level
  have bp : 0 < B := by linarith
  let S := {z ∈ zeroBox F B | D.mkQ z = D.mkQ x}
  let q := invariantBinaryCoefficients L u v x
  let coord (z : Vec K n) (i : Fin 2) := (z-x) (j i)
  have dif (z) (hz : z ∈ S) : z-x ∈ D := by
    apply (Submodule.Quotient.mk_eq_zero D).mp
    exact (D.mkQ.map_sub z x).trans (sub_eq_zero.mpr hz.2)
  have recover (z) (hz : z ∈ S) : z-x = coord z 0 • (u:Vec K n)+coord z 1 • (v:Vec K n) :=
    congrArg Subtype.val (rep ⟨z-x,dif z hz⟩)
  have full := count q (R*B) (big.trans (le_mul_of_one_le_left bp.le oneR)) disc level
  have maps : Set.MapsTo coord S (zeroBox (affineBinaryPolynomial q) (R*B)) := by
    intro z hz
    have box := integralDifference_mem bp.le hz.1.1 orig.1
    refine ⟨⟨fun i ↦ box.1 (j i),fun i ↦ box.2 (j i)⟩,?_⟩
    have eq := invariantBinary_fibreEquation F D a L na sub factor u v x (coord z 0) (coord z 1)
    rw [← recover z hz,add_sub_cancel,hz.1.2,orig.2,sub_zero,mul_zero] at eq
    exact (affineBinaryPolynomial_eval q _).trans ((mul_eq_zero.mp eq.symm).resolve_left off)
  have inject : S.InjOn coord := by
    intro z hz y hy eq
    exact sub_left_inj.mp (show z-x = y-x by rw [recover z hz,recover y hy,eq])
  exact ⟨Set.Finite.of_injOn maps inject full.1,(Nat.cast_le.mpr
    (Set.ncard_le_ncard_of_injOn coord maps inject full.1)).trans (full.2.trans_eq
      (by rw [Real.mul_rpow posR.le bp.le,mul_assoc]))⟩

/-- The complete rank-two binary block of `Claim.twoShortDirections`, in the original box
and over every fixed number field. The exceptional critical quadric
and the invariant hyperplane are included in the estimate. -/
theorem twoShortDirections_rankTwo (lattice : Claim.latticeMinima) (flag : Claim.divisibilityOnFlag)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 3 ≤ n)
    (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E D : Submodule K (Vec K n)) (a : Vec K n)
      (L : D →ₗ[K] Vec K n) (B : ℝ), geoForm 3 F → 2 ≤ B → coeffHeight F ≤ A*B^A →
      invariantSection F H E → shortFree F B → D ≤ E → finrank K D = 2 →
      relMinimum D 1 * relMinimum D 2 ≤ A*B → LinearMap.ker (dotProductEquiv K _ a) = H → a ≠ 0 →
      (∀ u : D, polar F u = linForm a*linForm (L u)) →
      (∀ u : D, (∀ w : D, L u ⬝ᵥ (w:Vec K n) = 0) → u = 0) →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2+η)) := by
  obtain ⟨e,pe,fibre⟩ := invariantRankTwo_fibreCount K n (η/2) (by positivity)
  obtain ⟨c,pc,sum⟩ := twoShortDirections_smallFibres lattice flag K n hn A η e hA hη pe
  obtain ⟨h,ph,cutH⟩ := cubicHyperplane_zeroBox K n
  obtain ⟨g,pg,cutQ⟩ := cubicQuadric_zeroBox K n
  refine ⟨h+g+c,by positivity,?_⟩
  intro F H E D a L B cubic big coeff inv free sub rank prod ker na factor nondeg
  have unit : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le unit
  have onD (w : D) : a ⬝ᵥ (w:Vec K n) = 0 := show (w:Vec K n) ∈ LinearMap.ker (dotProductEquiv K _ a) from
    ker ▸ (sub.trans inv.2.1) w.property
  obtain ⟨j,u,v,rep,indep⟩ := binaryPlane_coordinateFrame D rank
  have sym := invariantPolar_symmetric F D a L na onD factor v u
  have det := binaryPlane_formDet_ne_zero D j u v rep indep L sym nondeg
  obtain ⟨nz,test⟩ := invariantBinaryLevelQuadric_regular L u v sym det
  let Q := invariantBinaryLevelQuadric L u v
  let S := {x | (x ∉ H ∧ x ∈ zeroBox F B) ∧ eval x Q ≠ 0}
  have main : CardBound S (c*B^((n:ℝ)-2+η)) := by
    apply sum F H E D B S cubic big coeff inv free sub rank prod (fun _ hx ↦ hx.1)
    intro x hx
    have off : a ⬝ᵥ x ≠ 0 := fun z ↦ hx.1.1 (ker ▸ (show x ∈ LinearMap.ker (dotProductEquiv K _ a) from z))
    obtain ⟨disc,level⟩ := test x
    have pts := fibre F D a L j u v x B big rep na onD factor hx.1.2 off disc
      (level ▸ mul_ne_zero (by norm_num) hx.2)
    exact pts.subset (fun z hz ↦ ⟨hz.1.1.2,hz.2⟩)
  have cuts := (cutH F H B cubic inv.1 unit).union
    (cutQ F Q B cubic (invariantBinaryLevelQuadric_homogeneous L u v) nz unit)
  have all := (cuts.union main).subset (S := zeroBox F B) (by
    intro x hx
    by_cases off : x ∈ H
    · exact Or.inl (Or.inl ⟨hx,off⟩)
    by_cases zero : eval x Q = 0
    · exact Or.inl (Or.inr ⟨hx,zero⟩)
    exact Or.inr ⟨⟨off,hx⟩,zero⟩)
  apply all.weaken
  have powers := Real.rpow_le_rpow_of_exponent_le unit (show (n:ℝ)-2 ≤ n-2+η by linarith)
  calc
    _ = (h+g)*B^((n:ℝ)-2)+c*B^((n:ℝ)-2+η) := by ring
    _ ≤ (h+g)*B^((n:ℝ)-2+η)+c*B^((n:ℝ)-2+η) := by gcongr
    _ = _ := (add_mul ..).symm

end DimensionGrowth
