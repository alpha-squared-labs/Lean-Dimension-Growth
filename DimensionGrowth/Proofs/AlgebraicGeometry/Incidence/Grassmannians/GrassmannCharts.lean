/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights

/-! Grassmann charts in original coordinate positions. A chart with
normalized rows [I | X] has full frames [P | PX] after listing the pivot
columns first. Allowing all P gives a polynomial cover with r² parameters. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped BigOperators Matrix

namespace DimensionGrowth

variable {k : Type} [Field k] {r s n : ℕ}

/-- The coordinates X = P⁻¹N on the chart with pivot block P and
complementary block N. Applications require an invertible pivot. -/
def grassmannChartCoordinates (e : Fin r ⊕ Fin s ≃ Fin n) (A : Matrix (Fin r) (Fin n) k) :
    Vec k (r * s) :=
  let P := A.submatrix id (e ∘ Sum.inl)
  let N := A.submatrix id (e ∘ Sum.inr)
  fun j ↦ let i := finProdFinEquiv.symm j; (P⁻¹ * N) i.1 i.2

private def chartFramePolynomials (k : Type) [Field k] (e : Fin r ⊕ Fin s ≃ Fin n) :
    Fin (r * n) → Poly k (r * s + r * r) :=
  fun j ↦
    let p : Fin r × Fin n := finProdFinEquiv.symm j
    let pivot (i l : Fin r) := X ((finProdFinEquiv (i, l)).natAdd (r * s))
    let coord (i : Fin r) (l : Fin s) := X ((finProdFinEquiv (i, l)).castAdd (r * r))
    Sum.elim (pivot p.1) (fun l ↦ ∑ i, pivot p.1 i * coord i l) (e.symm p.2)

private theorem chartFrame_degree (e : Fin r ⊕ Fin s ≃ Fin n) (j) :
    (chartFramePolynomials k e j).totalDegree ≤ 2 := by
  unfold chartFramePolynomials
  dsimp only
  cases e.symm (finProdFinEquiv.symm j).2 with
  | inl i => simp
  | inr l => exact totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul ..).trans (by simp)

private theorem frame_mem_chartImage (e : Fin r ⊕ Fin s ≃ Fin n) (A : Matrix (Fin r) (Fin n) k)
    (hp : IsUnit (A.submatrix id (e ∘ Sum.inl)).det) (Z : Set (Vec k (r * s)))
    (hx : grassmannChartCoordinates e A ∈ Z) :
    (fun j ↦ let p := finProdFinEquiv.symm j; A p.1 p.2) ∈ parametrizedImage Z (chartFramePolynomials k e) := by
  let P := A.submatrix id (e ∘ Sum.inl)
  let N := A.submatrix id (e ∘ Sum.inr)
  let t (j : Fin (r * r)) := let p := finProdFinEquiv.symm j; P p.1 p.2
  refine ⟨grassmannChartCoordinates e A, hx, t, ?_⟩
  funext j
  obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨l, rfl⟩ := e.surjective l
  cases l with
  | inl l =>
    simp only [chartFramePolynomials, Equiv.symm_apply_apply, Sum.elim_inl, eval_X,
      Fin.append_right, t, P, Matrix.submatrix_apply, id_eq, Function.comp_apply]
  | inr l =>
    have eq := congrArg (fun M : Matrix (Fin r) (Fin s) k ↦ M i l)
      (Matrix.mul_nonsing_inv_cancel_left P N hp)
    simpa only [chartFramePolynomials, Equiv.symm_apply_apply, Sum.elim_inr, map_sum, map_mul,
      eval_X, Fin.append_left, Fin.append_right, t, grassmannChartCoordinates, Matrix.mul_apply,
      Matrix.submatrix_apply, Function.comp_apply, id_eq, P, N] using eq

/-- A family of chart loci of codimension c in Gr(r,r+s) lifts to
a bounded-complexity cover of the same codimension in the full matrix
space. The degree and chart budget are fixed before the field and loci. -/
theorem grassmannChartFrameCover (b r s n : ℕ) (dim : r + s = n) :
    ∃ D, ∀ (k : Type) [Field k] [IsAlgClosed k]
      (Z : (Fin r ⊕ Fin s ≃ Fin n) → Set (Vec k (r * s))) (c : ℕ),
      c ≤ r * s → (∀ e, complexity (Z e) b ∧ dimAtMost (Z e) ((r * s - c : ℕ) : ℤ)) →
      ∃ S : Set (Vec k (r * n)), complexity S D ∧ dimAtMost S ((r * n - c : ℕ) : ℤ) ∧
        ∀ (A : Matrix (Fin r) (Fin n) k) (e : Fin r ⊕ Fin s ≃ Fin n),
          IsUnit (A.submatrix id (e ∘ Sum.inl)).det → grassmannChartCoordinates e A ∈ Z e →
          (fun j ↦ let p := finProdFinEquiv.symm j; A p.1 p.2) ∈ S := by
  classical
  let I := Fin r ⊕ Fin s ≃ Fin n
  let ord := Fintype.equivFin I
  obtain ⟨d, bound⟩ := parametrizedImage_complexity (r * s) (r * r) (r * n) b 2
  refine ⟨r * n + Fintype.card I * d, ?_⟩
  intro k _ _ Z c hc charts
  let part (i : Fin (Fintype.card I)) := parametrizedImage (Z (ord.symm i)) (chartFramePolynomials k (ord.symm i))
  refine ⟨⋃ i, part i, complexity_iUnion_fin part (fun i ↦ bound k _ _ (charts _).1 (chartFrame_degree _)),
    dimAtMost_iUnion_fin part (fun i ↦ ?_), ?_⟩
  · let e := ord.symm i
    rcases (charts e).2 with empty | ⟨v, hd, le⟩
    · left
      exact Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨x, hx, _⟩ ↦ (show x ∉ Z e by simp [empty]) hx
    · apply dimAtMost_of_affineDim_le
      have h := parametrizedImage_dimension (Z e) (chartFramePolynomials k e)
      rw [hd] at h
      apply h.trans
      have eq : r * n = r * r + r * s := by rw [← dim, Nat.mul_add]
      exact_mod_cast (show v + r * r ≤ r * n - c by omega)
  · intro A e hp hx
    apply Set.mem_iUnion.mpr
    refine ⟨ord e, ?_⟩
    simpa only [part, Equiv.symm_apply_apply] using frame_mem_chartImage e A hp (Z e) hx

/-- The arithmetic Grassmann estimate with the geometric hypotheses
on the standard charts of Gr(r+1,n+1). Its constant is uniform in the
chart equations, the subspaces, and all relative widths. -/
theorem grassmannChart_count (K : Type) [Field K] [NumberField K] (b r s n : ℕ)
    (dim : r + 1 + s = n + 1) :
    ∃ C ≥ (1 : ℝ), ∀ (T : Set (Submodule K (Vec K (n + 1))))
      (Z : (Fin (r + 1) ⊕ Fin s ≃ Fin (n + 1)) → Set (Vec (Alg K) ((r + 1) * s)))
      (c : ℕ) (L : Fin (r + 1) → ℝ), c ≤ (r + 1) * s → 1 ≤ L 0 → (∀ i, L 0 ≤ L i) →
      (∀ e, complexity (Z e) b ∧ dimAtMost (Z e) (((r + 1) * s - c : ℕ) : ℤ)) →
      (∀ U ∈ T, ∃ z : Fin (r + 1) → Vec K (n + 1), LinearIndependent K z ∧
        Submodule.span K (Set.range z) = U ∧ ∀ i, z i ∈ integralBox K (n + 1) (L i)) →
      (∀ z : Fin (r + 1) → Vec K (n + 1), LinearIndependent K z → Submodule.span K (Set.range z) ∈ T →
        ∀ e : Fin (r + 1) ⊕ Fin s ≃ Fin (n + 1), IsUnit ((Matrix.of z).submatrix id (e ∘ Sum.inl)).det →
          grassmannChartCoordinates e ((Matrix.of z).map (algebraMap K (Alg K))) ∈ Z e) →
      CardBound T (C * (∏ i, L i) ^ n * L 0 ^ (r + 1) / L 0 ^ c) := by
  obtain ⟨D, cover⟩ := grassmannChartFrameCover b (r + 1) s (n + 1) dim
  obtain ⟨C, hC, count⟩ := grassmannFrame_count K D r n
  refine ⟨C, hC, ?_⟩
  intro T Z c L hc hJ small charts bases hz
  obtain ⟨S, hs, he, includes⟩ := cover (Alg K) Z c hc charts
  apply count T S c L (hc.trans (Nat.mul_le_mul_left _ (by omega))) hJ small hs he bases
  intro z hi hzt
  let A := Matrix.of z
  let φ := algebraMap K (Alg K)
  obtain ⟨e, hp⟩ := independentFrame_pivot A hi dim
  apply includes (A.map φ) e _ (hz z hi hzt e hp)
  change IsUnit ((φ.mapMatrix (A.submatrix id (e ∘ Sum.inl))).det)
  rw [← RingHom.map_det]
  exact hp.map φ

end DimensionGrowth
