/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannCharts
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
public import DimensionGrowth.Statements.Flags

/-! Schubert incidences used for cubic sections. Containing q independent
geometric vectors imposes q·s conditions on Gr(r,r+s). The resulting
number-field count is uniform in those vectors. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped BigOperators Matrix

namespace DimensionGrowth

variable {k : Type} [Field k]

/-- Matrix entries in the row-major coordinates of an affine Grassmann chart. -/
def entryMatrix {r s : ℕ} (x : Vec k (r * s)) : Matrix (Fin r) (Fin s) k :=
  Matrix.of fun i j ↦ x (finProdFinEquiv (i, j))

/-- In a chart [I | X], the given rows [H | N] lie in the section
exactly when HX = N. -/
def containingChart {q r s n : ℕ} (e : Fin r ⊕ Fin s ≃ Fin n) (E : Matrix (Fin q) (Fin n) k) :
    Set (Vec k (r * s)) :=
  {x | E.submatrix id (e ∘ Sum.inl) * entryMatrix x = E.submatrix id (e ∘ Sum.inr)}

/-- The actual vectors of the section with normalized row frame [I | W]. -/
def chartSection {r s n : ℕ} (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec k (r*s)) : Set (Vec k n) :=
  {v | ∀ j : Fin s, ∑ i : Fin r, v (e (.inl i)) * W (finProdFinEquiv (i,j)) = v (e (.inr j))}

theorem containingChart_iff_rows {q r s n : ℕ} (e : Fin r ⊕ Fin s ≃ Fin n)
    (E : Matrix (Fin q) (Fin n) k) (W : Vec k (r*s)) :
    W ∈ containingChart e E ↔ ∀ i, E.row i ∈ chartSection e W := by
  change E.submatrix id (e ∘ Sum.inl) * entryMatrix W = E.submatrix id (e ∘ Sum.inr) ↔ _
  exact ⟨fun h i j ↦ congrArg (fun M : Matrix (Fin q) (Fin s) k ↦ M i j) h,
    fun h ↦ Matrix.ext fun i j ↦ h i j⟩

theorem affineLinearFibre_dimension [Infinite k] {m n : ℕ} (f : Vec k n →ₗ[k] Vec k m)
    (y : Vec k m) : dimAtMost {x | f x = y} (finrank k (LinearMap.ker f)) := by
  classical
  let S := {x | f x = y}
  rcases S.eq_empty_or_nonempty with empty | ⟨u, hu⟩
  · exact Or.inl empty
  let U := LinearMap.ker f
  let d := finrank k U
  let b := finBasis k U
  let F (j : Fin n) : Poly k (d + 0) :=
    C (u j) + ∑ i : Fin d, X (i.castAdd 0) * C ((b i : Vec k n) j)
  have sub : S ⊆ parametrizedImage (Set.univ : Set (Vec k d)) F := by
    intro z hz
    let w : U := ⟨z - u, by change f (z - u) = 0; rw [map_sub, show f z = y from hz, show f u = y from hu, sub_self]⟩
    refine ⟨b.equivFun w, Set.mem_univ _, Fin.elim0, funext fun j ↦ ?_⟩
    have eq := congrArg (fun p : U ↦ (p : Vec k n) j) (b.sum_equivFun w)
    change eval (Fin.append (b.equivFun w) Fin.elim0) (F j) = z j
    simp only [F, map_add, map_sum, map_mul, eval_C, eval_X, Fin.append_left]
    have sum : ∑ i, b.equivFun w i * (b i : Vec k n) j = z j - u j := by
      simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
        smul_eq_mul, w, Pi.sub_apply] using eq
    rw [sum, add_sub_cancel]
  apply dimAtMost_of_affineDim_le
  exact (affineDim_mono sub).trans ((parametrizedImage_dimension _ F).trans_eq (by simp [affineDim_univ, d, U]))

private def leftMultiply {r q s : ℕ} (H : Matrix (Fin q) (Fin r) k) :
    Vec k (r * s) →ₗ[k] Vec k (q * s) where
  toFun x j := let p := finProdFinEquiv.symm j; (H * entryMatrix x) p.1 p.2
  map_add' x y := by ext j; simp [entryMatrix, Matrix.mul_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by ext j; simp [entryMatrix, Matrix.mul_apply, Finset.mul_sum, mul_left_comm]

/-- On each original Grassmann chart the locus containing a fixed
independent q-frame has dimension at most rs−qs and a presentation by
qs affine linear equations. This includes charts where the locus is empty. -/
theorem containingChart_geometry [Infinite k] {q r s n : ℕ} (e : Fin r ⊕ Fin s ≃ Fin n)
    (E : Matrix (Fin q) (Fin n) k) (hi : LinearIndependent k E.row) :
    complexity (containingChart e E) (r * s + q * s + 1) ∧
      dimAtMost (containingChart e E) ((r * s - q * s : ℕ) : ℤ) := by
  classical
  let H := E.submatrix id (e ∘ Sum.inl)
  let N := E.submatrix id (e ∘ Sum.inr)
  let value (j : Fin (q * s)) := let p := finProdFinEquiv.symm j; N p.1 p.2
  let op : Vec k (r * s) →ₗ[k] Vec k (q * s) := leftMultiply H
  have solution (x : Vec k (r * s)) : x ∈ containingChart e E ↔ op x = value := by
    constructor
    · intro h; exact funext fun j ↦ congrArg (fun M : Matrix (Fin q) (Fin s) k ↦
        M (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) h
    · intro h
      change H * entryMatrix x = N
      ext i j
      simpa only [op, leftMultiply, value, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
        using congrFun h (finProdFinEquiv (i, j))
  let eqn (j : Fin (q * s)) : Poly k (r * s) :=
    let p := finProdFinEquiv.symm j
    (∑ i, C (H p.1 i) * X (finProdFinEquiv (i, p.2))) - C (value j)
  have ev (j x) : eval x (eqn j) = op x j - value j := by simp [eqn, op, leftMultiply, entryMatrix, Matrix.mul_apply]
  constructor
  · let chart : Chart k (r * s) := ⟨List.ofFn eqn, []⟩
    refine ⟨by omega, [chart], by simp, ?_, ?_⟩
    · intro U hU
      obtain rfl := List.mem_singleton.mp hU
      refine ⟨by simp [chart]; omega, ?_⟩
      intro f hf
      obtain ⟨j, rfl⟩ : ∃ j, eqn j = f := by simpa [chart] using hf
      apply (totalDegree_sub ..).trans (max_le _ (by simp))
      exact totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul ..).trans (by simp)
    · ext x
      rw [solution, funext_iff]
      simp [chart, Chart.carrier, ev, sub_eq_zero]
  · rcases (containingChart e E).eq_empty_or_nonempty with empty | ⟨x, hx⟩
    · exact Or.inl empty
    have hN : H * entryMatrix x = N := hx
    let B : Matrix (Fin r) (Fin n) k := Matrix.of fun i j ↦
      Sum.elim ((1 : Matrix (Fin r) (Fin r) k) i) ((entryMatrix x) i) (e.symm j)
    have fact : H * B = E := by
      ext i j
      obtain ⟨j, rfl⟩ := e.surjective j
      cases j with
      | inl j => simp [B, H, Matrix.mul_apply, Matrix.one_apply]
      | inr j =>
        simpa only [B, Matrix.mul_apply, Matrix.of_apply, Equiv.symm_apply_apply, Sum.elim_inr,
          N, Matrix.submatrix_apply, id_eq, Function.comp_apply] using congrArg (fun M ↦ M i j) hN
    have surj : Function.Surjective H.mulVec := by
      intro v
      obtain ⟨u, hu⟩ := hi.mulVec_surjective v
      exact ⟨B *ᵥ u, by rw [Matrix.mulVec_mulVec, fact, hu]⟩
    have onto : Function.Surjective op := by
      intro y
      choose t ht using fun j : Fin s ↦ surj (fun i ↦ y (finProdFinEquiv (i, j)))
      refine ⟨fun i ↦ let p := finProdFinEquiv.symm i; t p.2 p.1, funext fun j ↦ ?_⟩
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective j
      simpa only [op, leftMultiply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, entryMatrix,
        Matrix.of_apply, Equiv.symm_apply_apply, Matrix.mulVec, dotProduct] using congrFun (ht j) i
    have dim := op.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at dim
    have locus : containingChart e E = {x | op x = value} := Set.ext solution
    rw [locus, ← show finrank k (LinearMap.ker op) = r * s - q * s by omega]
    exact affineLinearFibre_dimension op value

theorem baseSpace_span_frame {K : Type} [Field K] {r n : ℕ} (z : Fin r → Vec K n) :
    baseSpace (Submodule.span K (Set.range z)) =
      Submodule.span (Alg K) (Set.range ((Matrix.of z).map (algebraMap K (Alg K))).row) := by
  classical
  let φ := algebraMap K (Alg K)
  apply le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
    apply (Submodule.mem_span_range_iff_exists_fun (Alg K)).mpr
    refine ⟨fun i ↦ φ (a i), funext fun j ↦ ?_⟩
    simp [φ, extendVec, Finset.sum_apply, Algebra.smul_def]
  · rintro _ ⟨i, rfl⟩
    exact ⟨z i, Submodule.subset_span (Set.mem_range_self i), rfl⟩

theorem contains_of_span {q r s n : ℕ} (e : Fin r ⊕ Fin s ≃ Fin n)
    (E : Matrix (Fin q) (Fin n) k) (A : Matrix (Fin r) (Fin n) k)
    (h : ∀ i, E.row i ∈ Submodule.span k (Set.range A.row))
    (hp : IsUnit (A.submatrix id (e ∘ Sum.inl)).det) :
    grassmannChartCoordinates e A ∈ containingChart e E := by
  classical
  choose coeff hc using fun i ↦ (Submodule.mem_span_range_iff_exists_fun k).mp (h i)
  let M := Matrix.of coeff
  have fact : M * A = E := by
    ext i j
    simpa [M, Matrix.mul_apply, Finset.sum_apply] using congrFun (hc i) j
  let P := A.submatrix id (e ∘ Sum.inl)
  let N := A.submatrix id (e ∘ Sum.inr)
  have entries : entryMatrix (grassmannChartCoordinates e A) = P⁻¹ * N := by
    ext i j; simp only [entryMatrix, grassmannChartCoordinates, Matrix.of_apply, Equiv.symm_apply_apply, P, N]
  change E.submatrix id (e ∘ Sum.inl) * _ = E.submatrix id (e ∘ Sum.inr)
  rw [← fact, entries]
  change (M * P) * (P⁻¹ * N) = M * N
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left P N hp]

/-- Every geometric vector in the scalar extension of the original row
space satisfies the normalized chart equations, for every invertible pivot. -/
theorem baseSpace_subset_chartSection {K : Type} [Field K] {r s n : ℕ}
    (e : Fin r ⊕ Fin s ≃ Fin n) (z : Fin r → Vec K n)
    (hp : IsUnit ((Matrix.of z).submatrix id (e ∘ Sum.inl)).det) :
    (baseSpace (Submodule.span K (Set.range z)) : Set (Vec (Alg K) n)) ⊆
      chartSection e (grassmannChartCoordinates e ((Matrix.of z).map (algebraMap K (Alg K)))) := by
  intro v hv
  let φ := algebraMap K (Alg K)
  let E : Matrix (Fin 1) (Fin n) (Alg K) := Matrix.of fun _ ↦ v
  have h := contains_of_span e E ((Matrix.of z).map φ) (fun _ ↦ baseSpace_span_frame z ▸ hv) (by
    change IsUnit ((φ.mapMatrix ((Matrix.of z).submatrix id (e ∘ Sum.inl))).det)
    rw [← RingHom.map_det]
    exact hp.map φ)
  exact (containingChart_iff_rows e E _).mp h 0

/-- Conversely a vector satisfying the normalized equations is the row
combination with coefficients given by its pivot entries times P⁻¹. -/
theorem baseSpace_eq_chartSection {K : Type} [Field K] {r s n : ℕ}
    (e : Fin r ⊕ Fin s ≃ Fin n) (z : Fin r → Vec K n)
    (hp : IsUnit ((Matrix.of z).submatrix id (e ∘ Sum.inl)).det) :
    (baseSpace (Submodule.span K (Set.range z)) : Set (Vec (Alg K) n)) =
      chartSection e (grassmannChartCoordinates e ((Matrix.of z).map (algebraMap K (Alg K)))) := by
  apply Set.Subset.antisymm (baseSpace_subset_chartSection e z hp)
  intro x hx
  let φ := algebraMap K (Alg K)
  let A := (Matrix.of z).map φ
  let P := A.submatrix id (e ∘ Sum.inl)
  let N := A.submatrix id (e ∘ Sum.inr)
  let h := x ∘ e ∘ Sum.inl
  let a := h ᵥ* P⁻¹
  have unit : IsUnit P.det := by
    change IsUnit ((φ.mapMatrix ((Matrix.of z).submatrix id (e ∘ Sum.inl))).det)
    rw [← RingHom.map_det]
    exact hp.map φ
  change x ∈ baseSpace (Submodule.span K (Set.range z))
  rw [baseSpace_span_frame]
  apply (Submodule.mem_span_range_iff_exists_fun (Alg K)).mpr
  refine ⟨a, funext fun j ↦ ?_⟩
  obtain ⟨j, rfl⟩ := e.surjective j
  cases j with
  | inl j =>
    have eq : a ᵥ* P = h := by
      change (h ᵥ* P⁻¹) ᵥ* P = h
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul P unit, Matrix.vecMul_one]
    simpa only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h, P, A, φ,
      Matrix.submatrix_apply, Matrix.row, Function.comp_apply, id_eq] using congrFun eq j
  | inr j =>
    have eq : a ᵥ* N = h ᵥ* (P⁻¹ * N) := Matrix.vecMul_vecMul ..
    have right : (h ᵥ* (P⁻¹ * N)) j = x (e (.inr j)) := by
      simpa only [grassmannChartCoordinates, Equiv.symm_apply_apply, Matrix.vecMul, dotProduct, h, P, N, A, φ,
        Function.comp_apply] using hx j
    simpa only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, N, A, φ,
      Matrix.submatrix_apply, Matrix.row, Function.comp_apply, id_eq] using (congrFun eq j).trans right

/-- Uniform count with prescribed real row widths for subspaces through
a fixed geometric q-plane (vector dimension q). The vectors may lie
over the algebraic closure of K. The case q = 1 in Gr(4,6) is the
point-vertex incidence in the cubic fourfold count. -/
theorem grassmannContaining_count (K : Type) [Field K] [NumberField K] (q r s n : ℕ)
    (hq : q ≤ r + 1) (dim : r + 1 + s = n + 1) :
    ∃ C ≥ (1 : ℝ), ∀ (E : Matrix (Fin q) (Fin (n + 1)) (Alg K)) (L : Fin (r + 1) → ℝ),
      LinearIndependent (Alg K) E.row → 1 ≤ L 0 → (∀ i, L 0 ≤ L i) →
      CardBound {U : Submodule K (Vec K (n + 1)) | (∀ i, E.row i ∈ baseSpace U) ∧
        ∃ z : Fin (r + 1) → Vec K (n + 1), LinearIndependent K z ∧
          Submodule.span K (Set.range z) = U ∧ ∀ i, z i ∈ integralBox K (n + 1) (L i)}
        (C * (∏ i, L i) ^ n * L 0 ^ (r + 1) / L 0 ^ (q * s)) := by
  let b := (r + 1) * s + q * s + 1
  obtain ⟨C, hC, count⟩ := grassmannChart_count K b r s n dim
  refine ⟨C, hC, ?_⟩
  intro E L hi hJ small
  let T := {U : Submodule K (Vec K (n + 1)) | (∀ i, E.row i ∈ baseSpace U) ∧
    ∃ z : Fin (r + 1) → Vec K (n + 1), LinearIndependent K z ∧
      Submodule.span K (Set.range z) = U ∧ ∀ i, z i ∈ integralBox K (n + 1) (L i)}
  apply count T (fun e ↦ containingChart e E) _ L (Nat.mul_le_mul_right s hq) hJ small
    (fun e ↦ containingChart_geometry e E hi) (fun _ hU ↦ hU.2)
  intro z _ hU e hp
  let φ := algebraMap K (Alg K)
  apply contains_of_span e E ((Matrix.of z).map φ)
  · intro i
    exact baseSpace_span_frame z ▸ hU.1 i
  · change IsUnit ((φ.mapMatrix ((Matrix.of z).submatrix id (e ∘ Sum.inl))).det)
    rw [← RingHom.map_det]
    exact hp.map φ

end DimensionGrowth
