/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.EffectivePlaneBertini
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeTernarySlices
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarGraphCorrelation
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFibreDifferences
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! A bounded integral graph in a fixed coordinate chart extends to a
triangular automorphism with unchanged first three coordinates. Controlling
its inverse directly gives polynomial dependence on the hypersurface degree
in the original relative-height to ternary-box reduction. -/

public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

private def ternaryGraphMatrix {k : Type} [Field k] {s D : ℕ} (u : Fin (3*s) → Fin (D+1)) :
    Matrix (Fin s) (Fin 3) k := fun j i ↦ ((u (finProdFinEquiv (i,j))).val : k)

private def ternaryShear {k : Type} [Field k] {s : ℕ} (L : Vec k 3 →ₗ[k] Vec k s) :
    Vec k (3+s) ≃ₗ[k] Vec k (3+s) :=
  LinearEquiv.ofLinearMap (polarGraphShear L) (polarGraphShear (-L))
    (by
      apply LinearMap.ext
      intro y
      obtain ⟨x,z,rfl⟩ : ∃ x z, y=Fin.append x z := ⟨front y,back y,Fin.append_castAdd_natAdd.symm⟩
      change polarGraphShear L (polarGraphShear (-L) (Fin.append x z)) = Fin.append x z
      rw [polarGraphShear_append,polarGraphShear_append]
      simp)
    (by
      apply LinearMap.ext
      intro y
      obtain ⟨x,z,rfl⟩ : ∃ x z, y=Fin.append x z := ⟨front y,back y,Fin.append_castAdd_natAdd.symm⟩
      change polarGraphShear (-L) (polarGraphShear L (Fin.append x z)) = Fin.append x z
      rw [polarGraphShear_append,polarGraphShear_append]
      simp)

private theorem ternaryShear_box {K : Type} [Field K] [NumberField K] {s D : ℕ}
    (u : Fin (3*s) → Fin (D+1)) {x : Vec K (3+s)} {B : ℝ} (nonneg : 0 ≤ B)
    (hx : x ∈ integralBox K (3+s) B) :
    (ternaryShear (ternaryGraphMatrix u).mulVecLin).symm x ∈
      integralBox K (3+s) ((6 * ((D:ℝ)+1))^(finrank ℚ K) * B) := by
  let r := finrank ℚ K
  let U := (3:ℝ)^r*((D:ℝ)+1)^r
  let A : Matrix (Fin s) (Fin 3) K := ternaryGraphMatrix u
  have uOne : 1≤U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith only [Nat.cast_nonneg D (α:=ℝ)]))
  have uPos := zero_le_one.trans uOne
  have frontBox : front x ∈ integralBox K 3 B := ⟨fun i ↦ hx.1 (i.castAdd s),fun i ↦ hx.2 (i.castAdd s)⟩
  have widened : B≤U*B := le_mul_of_one_le_left nonneg uOne
  have backBox : back x ∈ integralBox K s (U*B) :=
    ⟨fun j ↦ hx.1 (j.natAdd 3),fun j v ↦ (hx.2 (j.natAdd 3) v).trans widened⟩
  have product : A.mulVecLin (front x) ∈ integralBox K s (U*B) := by
    have row (j : Fin s) : A j ∈ integralBox K 3 (((D:ℝ)+1)^r) := by
      refine ⟨fun _ ↦ isIntegral_natCast _, ?_⟩
      intro i v
      change v (((u (finProdFinEquiv (i,j))).val:ℕ):K)^r ≤ ((D:ℝ)+1)^r
      rw [v.map_natCast]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (u (finProdFinEquiv (i,j))).isLt.le) _
    have coeff (j : Fin s) := integralDot_width (by positivity) nonneg (row j) frontBox
    exact ⟨fun j ↦ (coeff j).1,fun j v ↦ (coeff j).2 v⟩
  have diff := integralDifference_mem (mul_nonneg uPos nonneg) backBox product
  have factor : (6 * ((D:ℝ)+1))^r * B = 2^r*(U*B) := by
    dsimp only [U]
    rw [show 6 * ((D:ℝ)+1) = 2*(3*((D:ℝ)+1)) by ring, mul_pow, mul_pow]
    ring
  have incl : B ≤ 2^r*(U*B) := widened.trans (le_mul_of_one_le_left (mul_nonneg uPos nonneg)
    (one_le_pow₀ (by norm_num)))
  change Fin.append (front x) (back x + (-A.mulVecLin) (front x)) ∈ integralBox K (3+s) _
  rw [LinearMap.neg_apply,←sub_eq_add_neg,factor]
  exact ⟨fun i ↦ Fin.addCases (fun j ↦ by simpa using frontBox.1 j) (fun j ↦ by simpa using diff.1 j) i,
    fun i ↦ Fin.addCases (fun j v ↦ by simpa using (frontBox.2 j v).trans incl)
      (fun j v ↦ by simpa using diff.2 j v) i⟩

/-- A constant chosen before d and the equation puts all projective points
in a box of relative width C[6(d(d²+d+1)+1)]^[K:ℚ] B. Every ternary
fibre has degree d and geometrically integral highest-degree part. -/
theorem effectiveTernaryBoxSlices (K : Type) [Field K] [NumberField K] (s : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ {d : ℕ} (F : Poly K (3+s)), geoForm d F → 2≤d →
      ∃ G : Poly K (3+s), (∀ z : Vec K s, (freezeTrailing z G).totalDegree=d ∧
        geoForm d (homogeneousComponent d (freezeTrailing z G))) ∧ ∀ B ≥ (1:ℝ),
        (atHeight (hypersurface F) B).ncard ≤
          (zeroBox G (C*(6*((((d+1)*d+1)*d : ℕ):ℝ)+6)^finrank ℚ K*B)).ncard := by
  let _ : Nonempty (Fin (3+s)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨C,co,base⟩ := projectiveBoxInCoordinates (LinearEquiv.refl K (Vec K (3+s)))
  refine ⟨C,co,?_⟩
  intro d F form degree
  let D := ((d+1)*d+1)*d
  obtain ⟨u,good⟩ := geometricPlaneBertini_boundedGrid finSumFinEquiv F form degree
  let A : Matrix (Fin s) (Fin 3) K := ternaryGraphMatrix u
  let e := ternaryShear A.mulVecLin
  let J := chartSectionMap finSumFinEquiv (fun j ↦ ((u j).val:K))
  have complete (x : Vec K 3) : e (Fin.append x (0:Vec K s))=J x := by
    change polarGraphShear A.mulVecLin _ = _
    rw [polarGraphShear_append,zero_add]
    funext i
    cases i using Fin.addCases <;> simp [J,chartSectionMap,chartVector,entryMatrix,A,ternaryGraphMatrix,
      Matrix.vecMul,Matrix.mulVec,dotProduct,mul_comm,-Fin.natAdd_eq_addNat]
  let G := linearPullback e.toLinearMap F
  refine ⟨G,fun z ↦ ?_,?_⟩
  · obtain ⟨deg,top⟩ := fixedDegree_parallelSliceTop F form.1 J good e complete z
    exact ⟨deg,top ▸ good⟩
  · intro B bOne
    have bp := zero_le_one.trans bOne
    have cb := one_le_mul_of_one_le_of_one_le co bOne
    have pack := base F form.1 B bOne
    have same : linearPullback (LinearEquiv.refl K (Vec K (3+s))).toLinearMap F=F :=
      MvPolynomial.funext fun x ↦ eval_linearPullback _ x F
    rw [same] at pack
    apply pack.trans
    let T := C*(6*(D:ℝ)+6)^finrank ℚ K*B
    have eq : T = (6*((D:ℝ)+1))^(finrank ℚ K) * (C*B) := by
      dsimp only [T]; rw [mul_add, mul_one]; ring
    have tone : 1≤T := by rw [eq]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [Nat.cast_nonneg D (α:=ℝ)])) cb
    apply Set.ncard_le_ncard_of_injOn e.symm _ e.symm.injective.injOn (zeroBox_finite G T tone)
    intro x hx
    refine ⟨eq.symm ▸ ternaryShear_box u (zero_le_one.trans cb) hx.1,?_⟩
    rw [show G = _ from rfl, eval_linearPullback, LinearEquiv.coe_toLinearMap, e.apply_symm_apply]
    exact hx.2

/-- Uniform ternary affine counts in the enlarged box transfer to projective
hypersurface counts with an explicit polynomial projection cost. -/
theorem effectiveProjective_of_ternaryCount (K : Type) [Field K] [NumberField K] (s : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ {d : ℕ} (F : Poly K (3+s)) (B : ℝ), geoForm d F → 2≤d → 2≤B →
      let T := C*(6*((((d+1)*d+1)*d : ℕ):ℝ)+6)^finrank ℚ K*B
      ∀ U ≥ (0:ℝ), (∀ f : Poly K 3, f.totalDegree=d → geoForm d (homogeneousComponent d f) →
        CardBound (zeroBox f T) U) →
        CardBound (atHeight (hypersurface F) B) (((3:ℝ)^finrank ℚ K*T)^s*U) := by
  obtain ⟨C,co,slice⟩ := effectiveTernaryBoxSlices K s
  refine ⟨C,co,?_⟩
  intro d F B form degree big T U nonneg affine
  have bo : 1 ≤ B := by linarith
  have tone : 1 ≤ T := by
    dsimp only [T]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le co (one_le_pow₀ (by linarith only [Nat.cast_nonneg (((d+1)*d+1)*d) (α:=ℝ)]))) bo
  obtain ⟨G,top,count⟩ := slice F form degree
  have bound := parallelSliceBox_count G tone nonneg (fun z _ ↦ affine _ (top z).1 (top z).2)
  exact ⟨atHeight_finite ..,(Nat.cast_le.mpr (count B bo)).trans bound.2⟩

end DimensionGrowth
