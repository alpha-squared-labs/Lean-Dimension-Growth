/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonConstructibleCurveCount
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveCurveCharts
import all DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonBertiniNormals
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines

/-! The smooth projective curve input to Marmon's estimate in arbitrary
codimension, uniformly in the homogeneous coefficients over every finite
field. Count the selected ground chart and bound its omitted finite sets. -/

@[expose] public noncomputable section
open MvPolynomial Projectivization
open scoped Classical
namespace DimensionGrowth.Marmon

section Representatives
variable {k : Type} [Field k] {n r : ℕ} {fs : Fin r → Poly k n} {ds : Fin r → ℕ}
    (hom : ∀ i, (fs i).IsHomogeneous (ds i))

private def slicePoint (j : Fin n) (x : coordinateSlice fs j) : projectiveLocus fs := by
  have nz : x.val ≠ 0 := fun h ↦ one_ne_zero (x.property.2.symm.trans (congrFun h j))
  exact ⟨mk k x.val nz, (projectiveLocus_mk_iff hom nz).2 x.property.1⟩

private theorem slicePoint_injective (j : Fin n) : Function.Injective (slicePoint hom j) := by
  intro x y eq
  obtain ⟨u, hu⟩ := (mk_eq_mk_iff' k ..).1 (congrArg Subtype.val eq)
  have one : u = 1 := by simpa [Pi.smul_apply,x.property.2,y.property.2] using congrFun hu j
  subst u
  exact Subtype.ext (by simpa using hu.symm)

private theorem slicePoint_rep (p : projectiveLocus fs) {l : Fin n} (hl : p.val.rep l ≠ 0) :
    ∃ x : coordinateSlice fs l, slicePoint hom l x = p ∧ ∀ j, p.val.rep j = 0 → x.val j = 0 := by
  let v := (p.val.rep l)⁻¹ • p.val.rep
  have sol : v ∈ locus fs := fun i ↦ ((hom i).eval_smul _ _).trans (by rw [p.property i, mul_zero])
  let x : coordinateSlice fs l := ⟨v,sol,inv_mul_cancel₀ hl⟩
  refine ⟨x, Subtype.ext ?_, fun j hj ↦ by simp [x,v,Pi.smul_apply,hj]⟩
  calc
    (slicePoint hom l x).val = mk k p.val.rep p.val.rep_ne_zero :=
      (mk_eq_mk_iff' k ..).2 ⟨(p.val.rep l)⁻¹, rfl⟩
    _ = p.val := p.val.mk_rep

include hom in
private theorem slicePoint_count [Fintype k] (j : Fin n) :
    (coordinateSlice fs j).ncard ≤ (projectiveLocus fs).ncard ∧
      (projectiveLocus fs).ncard ≤ (coordinateSlice fs j).ncard +
        ∑ l : Fin n, ({x | x ∈ coordinateSlice fs l ∧ x j = 0} : Set _).ncard := by
  let boundary (l : Fin n) := {x | x ∈ coordinateSlice fs l ∧ x j = 0}
  let pack (v : (coordinateSlice fs j) ⊕ (Σ l, ↥(boundary l))) : projectiveLocus fs :=
    v.elim (slicePoint hom j) (fun ⟨l,x⟩ ↦ slicePoint hom l ⟨x.val,x.property.1⟩)
  have onto : Function.Surjective pack := by
    intro p
    by_cases hj : p.val.rep j = 0
    · obtain ⟨l, hl⟩ : ∃ l, p.val.rep l ≠ 0 := Function.ne_iff.mp p.val.rep_ne_zero
      obtain ⟨x, eq, zero⟩ := slicePoint_rep hom p hl
      exact ⟨.inr ⟨l,⟨x.val,x.property,zero j hj⟩⟩,eq⟩
    · obtain ⟨x, eq, _⟩ := slicePoint_rep hom p hj
      exact ⟨.inl x, eq⟩
  exact ⟨by simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective _ (slicePoint_injective hom j),
    by simpa only [Nat.card_sum,Nat.card_sigma,Nat.card_coe_set_eq,boundary] using Nat.card_le_card_of_surjective pack onto⟩

end Representatives

private theorem slice_complexity {k : Type} [Field k] {n r b : ℕ} (fs : Fin r → Poly k n)
    (low : ∀ i, (fs i).totalDegree ≤ b) (j : Fin n) :
    complexity (coordinateSlice fs j) (n + max (r+1) (max b 1) + 1) := by
  rw [coordinateSlice_locus]
  apply locus_complexity
  intro i
  cases i using Fin.lastCases with
  | last =>
    simpa only [Fin.snoc_last] using (totalDegree_sub (X j : Poly k n) 1).trans
      (max_le (by simp) (by simp) : max (X j : Poly k n).totalDegree (1 : Poly k n).totalDegree ≤ max b 1)
  | cast i => simpa using (low i).trans (le_max_left b 1)

/-- The main term is q+1 on the original projective fibre. The constant
depends only on the number of coordinates, the number of equations and
their degree bound. -/
theorem smoothProjectiveCurve_count (n r b : ℕ) (curve : n-r = 2) :
    ∃ C ≥ (0 : ℝ), ∀ (k : Type) [Field k] [Fintype k] (fs : Fin r → Poly k n) (ds : Fin r → ℕ),
      (∀ i, 1 ≤ ds i ∧ ds i ≤ b ∧ (fs i).IsHomogeneous (ds i)) →
      affineDim (locus (fun i ↦ geometric (fs i))) = ↑(n-r) →
      dimAtMost (singularCI (fun i ↦ geometric (fs i))) 0 →
      |((projectiveLocus fs).ncard : ℝ) - (residueSize k+1)| ≤ C * √(residueSize k) := by
  let B := n + max (r+1) (max b 1) + 1
  let Z := n + max 1 1 + 1
  obtain ⟨A, ha, count⟩ := constructibleCurve_count n B
  obtain ⟨E, he, finiteCount⟩ := finiteConstructible_card (B+Z+B*Z) n
  refine ⟨A+n*E+1, by positivity, fun k _ _ fs ds degrees dim small ↦ ?_⟩
  let g := fun i ↦ geometric (fs i)
  let h := fun i ↦ (degrees i).2.2
  have dh (i) : (g i).totalDegree ≤ b := ((h i).map _).totalDegree_le.trans (degrees i).2.1
  obtain ⟨j, prime, one, boundary⟩ := smoothProjectiveCurve_denseChart g ds
    (fun i ↦ (h i).map _) (fun i ↦ (degrees i).1) curve dim small
  let ι := algebraMap k (Alg k)
  have grid (l : Fin n) (x : Vec k n) : geomGrid (coordinateSlice g l) x ↔ x ∈ coordinateSlice fs l := by
    change ((∀ i, eval (ι ∘ x) (map ι (fs i)) = 0) ∧ ι (x l) = 1) ↔ ((∀ i, eval x (fs i) = 0) ∧ x l = 1)
    simp only [←MvPolynomial.map_eval, map_eq_zero_iff _ ι.injective, map_eq_one_iff _ ι.injective]
  have stable : topTwistGroundMask (coordinateSlice g j) := by
    intro σ x
    change ((∀ i, eval (extendVec σ.toRingHom x) (geometric (fs i)) = 0) ∧ σ (x j) = 1) ↔ _
    simp only [eval_geometric_conjugate, map_eq_zero_iff _ σ.injective, map_eq_one_iff _ σ.injective]
    rfl
  have main := count k _ (slice_complexity g dh j) stable one prime
  rw [show {x | geomGrid (coordinateSlice g j) x} = coordinateSlice fs j from Set.ext (grid j)] at main
  have totals := slicePoint_count h j
  have bound (l : Fin n) : (({x | x ∈ coordinateSlice fs l ∧ x j = 0} : Set _).ncard : ℝ) ≤ E := by
    let H := {x : Vec (Alg k) n | x j = 0}
    have hcx : complexity H Z := by
      have eq : H = locus (fun _ : Fin 1 ↦ (X j : Poly (Alg k) n)) := by ext; simp [H,locus]
      rw [eq]
      exact locus_complexity _ (b := 1) (fun _ ↦ by simp)
    let D := {x | x ∈ coordinateSlice g l ∧ x j = 0}
    have dcx : complexity D (B+Z+B*Z) := (slice_complexity g dh l).inter hcx
    have inject (x y : Vec k n) (eq : extendVec ι x = extendVec ι y) : x = y :=
      funext fun i ↦ ι.injective (congrFun eq i)
    have le := Set.ncard_le_ncard_of_injOn (s := {x | x ∈ coordinateSlice fs l ∧ x j = 0}) (t := D)
      (extendVec ι) (fun _ hx ↦ ⟨(grid l _).2 hx.1, by change ι _ = 0; rw [hx.2,map_zero]⟩)
      (fun x _ y _ ↦ inject x y) (boundary l)
    exact (Nat.cast_le (α := ℝ).mpr le).trans (finiteCount (Alg k) _ dcx (boundary l)).2
  let N := ((projectiveLocus fs).ncard : ℝ)
  let M := ((coordinateSlice fs j).ncard : ℝ)
  have low : M ≤ N := Nat.cast_le.mpr totals.1
  have high : N ≤ M+n*E := by
    have t := Nat.cast_le (α := ℝ).mpr totals.2
    rw [Nat.cast_add,Nat.cast_sum] at t
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun l _ ↦ bound l)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
    exact t.trans (add_le_add le_rfl sum)
  have sq := Real.one_le_sqrt.mpr (show 1 ≤ residueSize k by
    unfold residueSize; exact_mod_cast (show 1 ≤ Fintype.card k from Fintype.card_pos))
  have mainBounds := abs_le.mp main
  have en : 0 ≤ (n:ℝ)*E := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans he)
  change |N - (residueSize k+1)| ≤ _
  dsimp only [M] at low high
  rw [add_mul, add_mul, one_mul]
  exact abs_le.mpr ⟨by linarith [le_mul_of_one_le_right en sq], by linarith [le_mul_of_one_le_right en sq]⟩

end DimensionGrowth.Marmon
