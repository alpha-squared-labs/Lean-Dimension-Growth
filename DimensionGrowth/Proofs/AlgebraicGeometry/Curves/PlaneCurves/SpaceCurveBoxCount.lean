/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.OrdinarySpaceCurveProjection
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes

/-! Transfer a plane box count to the original affine space curve.
The integral projection only dilates the box by a factor depending on
the fixed grid and number field. Every affine image vector has first
coordinate one and therefore has at most e geometric lifts. -/

public noncomputable section
open MvPolynomial NumberField Module
open scoped Classical
namespace DimensionGrowth

theorem boundaryCentre_affine {K : Type} [Field K] (u : ℤ × ℤ) (c : K) (z : Vec K 3) :
    intMap (boundaryCentreMatrix u) (Fin.cons c z) = Fin.cons c (projectedBoundaryPair u z) := by
  rw [boundaryCentreMatrix_apply]
  funext i
  fin_cases i <;> rfl

/-- The dilation is at most (m+1)^[K:ℚ] on the grid 0,…,m−1. -/
theorem boundaryCentre_box {K : Type} [Field K] [NumberField K] {m : ℕ} {u : ℤ × ℤ}
    (grid : let S : Finset ℤ := (Finset.range m).map Nat.castEmbedding; u ∈ S ×ˢ S)
    {T : ℝ} (pos : 0 ≤ T) {z : Vec K 3} (hz : z ∈ integralBox K 3 T) :
    projectedBoundaryPair u z ∈ integralBox K 2 (((m:ℝ)+1)^finrank ℚ K*T) := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp grid
  obtain ⟨i,hi,ei⟩ := Finset.mem_map.mp h₁
  obtain ⟨j,hj,ej⟩ := Finset.mem_map.mp h₂
  let r := finrank ℚ K
  let R := T^((r:ℝ)⁻¹)
  have hR : 0 ≤ R := Real.rpow_nonneg pos _
  have power : R^r = T := Real.rpow_inv_natCast_pow pos finrank_pos.ne'
  have entry (a : ℕ) (ha : a < m) (l : Fin 3) : integralWidth (z l-(a:K)*z 2) (((m:ℝ)+1)^r*T) := by
    refine ⟨(hz.1 l).sub ((isIntegral_natCast a).mul (hz.1 2)),fun v ↦ ?_⟩
    have bound (n : Fin 3) : v (z n) ≤ R :=
      le_of_pow_le_pow_left₀ (n := r) finrank_pos.ne' hR ((hz.2 n v).trans_eq power.symm)
    have arch : v (z l-(a:K)*z 2) ≤ ((m:ℝ)+1)*R := calc
      _ ≤ v (z l)+v ((a:K)*z 2) := v.val.sub_le_add _ _
      _ ≤ R+(m:ℝ)*R := by
        rw [map_mul,v.map_natCast]
        exact add_le_add (bound _) (mul_le_mul (by exact_mod_cast ha.le) (bound _) (apply_nonneg ..) (Nat.cast_nonneg _))
      _ = _ := by ring
    exact (pow_le_pow_left₀ (apply_nonneg ..) arch r).trans_eq (by rw [mul_pow,power])
  have fst : u.1 = (i:ℤ) := ei.symm
  have snd : u.2 = (j:ℤ) := ej.symm
  have width (l : Fin 2) : integralWidth ((projectedBoundaryPair u z) l) (((m:ℝ)+1)^r*T) := by
    fin_cases l
    · simpa [projectedBoundaryPair,fst] using entry i (Finset.mem_range.mp hi) 0
    · simpa [projectedBoundaryPair,snd] using entry j (Finset.mem_range.mp hj) 1
  exact ⟨fun l ↦ (width l).1,fun l ↦ (width l).2⟩

theorem projectionKernel_eval {K E : Type*} [Field K] [Field E] [Algebra K E] {n m : ℕ}
    (I : Ideal (Poly K n)) (A : Matrix (Fin m) (Fin n) ℤ) {G : Poly K m}
    (relation : G ∈ RingHom.ker (projectionMap I A)) (z : Vec E n) (hz : z ∈ zeroLocus E I) :
    aeval (intMap A z) G = 0 := by
  have eq : (aeval (R := K) z).comp (aeval (projectionForms A)) = aeval (intMap A z) := by
    ext i
    simp only [AlgHom.comp_apply,aeval_X,aeval_projectionForms]
  rw [← eq,AlgHom.comp_apply]
  exact hz _ (Ideal.Quotient.eq_zero_iff_mem.mp relation)

/-- Count on the given space curve at its original width T by the
actual affine equation of its chosen image. The factor e counts all
fibres including the exceptional fibres of the birational map. -/
theorem spaceCurve_affineBox_count {K : Type} [Field K] [NumberField K] {m e : ℕ}
    (I : Ideal (Poly K 4)) (hi : IsProjectiveIdeal I) (geom : primeGeometric I)
    (degree : DimDegree I 1 e) (pos : 0 < e) (u : ℤ × ℤ)
    (grid : let S : Finset ℤ := (Finset.range m).map Nat.castEmbedding; u ∈ S ×ˢ S)
    (G : Poly K 3) (relation : G ∈ RingHom.ker (projectionMap I (boundaryCentreMatrix u)))
    (projection : projectionGeometry I (boundaryCentreMatrix u) G) (T : ℝ) (hT : 1 ≤ T) :
    let S := {z ∈ integralBox K 3 T | Fin.cons 1 z ∈ zeroLocus K I}
    S.Finite ∧ S.ncard ≤ e*(zeroBox (firstChart 1 G) (((m:ℝ)+1)^finrank ℚ K*T)).ncard := by
  intro S
  let A := boundaryCentreMatrix u
  let W := ((m:ℝ)+1)^finrank ℚ K*T
  have one : 1 ≤ W := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m] : 1 ≤ (m:ℝ)+1)) hT
  have finite : S.Finite := (Set.Finite.pi' (fun _ : Fin 3 ↦ (integralWidth_card K T hT).1)).subset
    (fun z hz i ↦ ⟨hz.1.1 i,hz.1.2 i⟩)
  let box := zeroBox (firstChart 1 G) W
  let f := projectedBoundaryPair (K := K) u
  have maps : Set.MapsTo f S box := by
    intro z hz
    refine ⟨boundaryCentre_box grid (zero_le_one.trans hT) hz.1,?_⟩
    rw [firstChart_eval,← boundaryCentre_affine]
    exact projectionKernel_eval I A relation _ hz.2
  let E := Alg K
  let ι := algebraMap K E
  let lift (z : Vec K 3) := extendVec ι (Fin.cons 1 z)
  have inj : Function.Injective lift := fun z w eq ↦ funext fun i ↦ ι.injective (congrFun eq i.succ)
  let s := finite.toFinset
  have fibres (y) (_hy : y ∈ s.image f) : (s.filter (fun z ↦ f z = y)).card ≤ e := by
    let v := extendVec ι (Fin.cons (1:K) y)
    have nv : v ≠ 0 := fun h ↦ (one_ne_zero : (1:E) ≠ 0) (by simpa [v,extendVec] using congrFun h 0)
    let D := zeroLocus E I ∩ (intMap A ⁻¹' {v})
    have df : D.Finite := projection.2.2.1 v
    have sub : Set.MapsTo lift (↑(s.filter fun z ↦ f z = y) : Set _) df.toFinset := by
      intro z hz
      obtain ⟨hs,eq⟩ := Finset.mem_filter.mp hz
      have on := (finite.mem_toFinset.mp hs).2
      apply df.mem_toFinset.mpr
      refine ⟨?_,?_⟩
      · intro g hg
        have natural := hom_eval₂ g (RingHom.id K) ι (Fin.cons 1 z)
        rw [RingHom.comp_id] at natural
        exact natural.symm.trans ((congrArg ι (on g hg)).trans ι.map_zero)
      · change intMap A (extendVec ι (Fin.cons 1 z)) = v
        rw [← intMap_extend,boundaryCentre_affine,show projectedBoundaryPair u z = y from eq]
    exact (Finset.card_le_card_of_injOn lift sub inj.injOn).trans ((Set.ncard_eq_toFinset_card D df) ▸
      projectionGeometry_fibreBound I hi geom degree pos A projection v nv)
  have fb := zeroBox_finite (firstChart 1 G) W one
  have sub : s.image f ⊆ fb.toFinset := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact fb.mem_toFinset.mpr (maps (finite.mem_toFinset.mp hz))
  refine ⟨finite,?_⟩
  rw [Set.ncard_eq_toFinset_card _ finite,Set.ncard_eq_toFinset_card _ fb]
  exact (Finset.card_le_mul_card_image s e fibres).trans (Nat.mul_le_mul_left _ (Finset.card_le_card sub))

end DimensionGrowth
