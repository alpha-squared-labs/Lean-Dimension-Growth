/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The Grassmann flags x ∈ W ⊆ ker(g) used in the smooth tangency
incidence. In a nonempty chart one row and one column of W are
determined by the remaining rectangular block. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped BigOperators
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- Each normalized row of the section [I | W] lies in the hyperplane
with the given covector. The sum uses the original coordinate positions. -/
def chartInHyperplane {r s n : ℕ} (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec k (r*s))
    (g : Vec k n) : Prop :=
  ∀ i : Fin r, (∑ j : Fin s, W (finProdFinEquiv (i,j)) * g (e (.inr j))) = -g (e (.inl i))

private def flagMap {r s : ℕ} (h : Vec k r) (g : Vec k s) :
    Vec k (r*s) →ₗ[k] Vec k (s+r) where
  toFun W := Fin.append (fun j ↦ ∑ i, h i * W (finProdFinEquiv (i,j)))
    (fun i ↦ ∑ j, W (finProdFinEquiv (i,j)) * g j)
  map_add' u v := by
    funext i
    cases i using Fin.addCases <;> simp [mul_add, add_mul, Finset.sum_add_distrib, -Fin.natAdd_eq_addNat]
  map_smul' a u := by
    funext i
    cases i using Fin.addCases <;> simp [Finset.mul_sum, mul_left_comm, mul_assoc, -Fin.natAdd_eq_addNat]

private theorem flagMap_ker_rank {r s : ℕ} (h : Vec k (r+1)) (g : Vec k (s+1))
    (i₀ : Fin (r+1)) (j₀ : Fin (s+1)) (hi : h i₀ ≠ 0) (hj : g j₀ ≠ 0) :
    finrank k (LinearMap.ker (flagMap h g)) ≤ r*s := by
  let U := LinearMap.ker (flagMap h g)
  let frame (p : Fin (r*s)) :=
    let q := finProdFinEquiv.symm p
    finProdFinEquiv (i₀.succAbove q.1, j₀.succAbove q.2)
  let L : U →ₗ[k] Vec k (r*s) :=
    { toFun := fun z ↦ (z : Vec k _) ∘ frame
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z zero
    let M := entryMatrix z.val
    have rows (j : Fin (s+1)) : ∑ i, h i * M i j = 0 := by
      have hz : flagMap h g z.val = 0 := z.property
      simpa [flagMap, M, entryMatrix] using congrFun hz (j.castAdd (r+1))
    have cols (i : Fin (r+1)) : ∑ j, M i j * g j = 0 := by
      have hz : flagMap h g z.val = 0 := z.property
      simpa [flagMap, M, entryMatrix, -Fin.natAdd_eq_addNat] using congrFun hz (i.natAdd (s+1))
    have off (i : Fin (r+1)) (hii : i ≠ i₀) (j : Fin (s+1)) (hjj : j ≠ j₀) : M i j = 0 := by
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hii
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hjj
      change (z : Vec k _) (finProdFinEquiv (i₀.succAbove a, j₀.succAbove b)) = 0
      have eq := congrFun zero (finProdFinEquiv (a,b))
      change (z : Vec k _) (frame (finProdFinEquiv (a,b))) = 0 at eq
      simpa only [frame, Equiv.symm_apply_apply] using eq
    have away (i : Fin (r+1)) (j : Fin (s+1)) (hjj : j ≠ j₀) : M i j = 0 := by
      by_cases hii : i = i₀
      · subst i
        have eq := rows j
        rw [Finset.sum_eq_single i₀ (fun a _ ha ↦ by rw [off a ha j hjj, mul_zero]) (by simp)] at eq
        exact (mul_eq_zero.mp eq).resolve_left hi
      · exact off i hii j hjj
    apply Subtype.ext
    funext p
    obtain ⟨⟨i,j⟩, rfl⟩ := finProdFinEquiv.surjective p
    change M i j = 0
    by_cases eq : j = j₀
    · subst j
      have hz := cols i
      rw [Finset.sum_eq_single j₀ (fun b _ hb ↦ by rw [away i b hb, zero_mul]) (by simp)] at hz
      exact (mul_eq_zero.mp hz).resolve_right hj
    exact away i j eq
  simpa only [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective inj

/-- Over a fixed geometric flag with nonzero point and covector the
section family in Gr(r+1,r+s+2) has chart dimension at most rs.
The flag need not be compatible; empty charts satisfy the same bound. -/
theorem grassmannFlag_dimension [Infinite k] {r s n : ℕ} (e : Fin (r+1) ⊕ Fin (s+1) ≃ Fin n)
    (x g : Vec k n) (hx : x ≠ 0) (hg : g ≠ 0) :
    dimAtMost {W | x ∈ chartSection e W ∧ chartInHyperplane e W g} ((r*s : ℕ) : ℤ) := by
  let Z := {W | x ∈ chartSection e W ∧ chartInHyperplane e W g}
  rcases Z.eq_empty_or_nonempty with empty | ⟨W, hW⟩
  · exact Or.inl empty
  let H := x ∘ e ∘ Sum.inl
  let G := g ∘ e ∘ Sum.inr
  obtain ⟨i, hi⟩ : ∃ i, H i ≠ 0 := by
    by_contra! all
    apply hx
    funext j
    obtain ⟨j, rfl⟩ := e.surjective j
    cases j with
    | inl j => exact all j
    | inr j =>
      have eq := hW.1 j
      change (∑ i, H i * _) = _ at eq
      simpa [all] using eq.symm
  obtain ⟨j, hj⟩ : ∃ j, G j ≠ 0 := by
    by_contra! all
    apply hg
    funext j
    obtain ⟨j, rfl⟩ := e.surjective j
    cases j with
    | inr j => exact all j
    | inl j =>
      have eq := hW.2 j
      change (∑ b, _ * G b) = -g (e (.inl j)) at eq
      simpa [all] using eq.symm
  let op := flagMap H G
  let y := Fin.append (x ∘ e ∘ Sum.inr) (fun i ↦ -g (e (.inl i)))
  have sub : Z ⊆ {w | op w = y} := by
    rintro w ⟨p,l⟩
    exact funext fun b ↦ Fin.addCases (fun i ↦ by simpa [op, y, flagMap, H] using p i)
      (fun i ↦ by simpa [op, y, flagMap, G, -Fin.natAdd_eq_addNat] using l i) b
  apply dimAtMost_of_affineDim_le
  apply ((affineDim_mono sub).trans (affineDim_le_of_dimAtMost (affineLinearFibre_dimension op y))).trans
  exact_mod_cast flagMap_ker_rank H G i j hi hj

/-- Orthogonality on the scalar extension of the original row space
implies the hyperplane equations for its normalized chart frame. -/
theorem chartInHyperplane_of_baseSpace {K : Type} [Field K] {r s n : ℕ}
    (e : Fin r ⊕ Fin s ≃ Fin n) (z : Fin r → Vec K n)
    (hp : IsUnit ((Matrix.of z).submatrix id (e ∘ Sum.inl)).det) (g : Vec (Alg K) n)
    (hg : ∀ v ∈ baseSpace (Submodule.span K (Set.range z)), dot v g = 0) :
    chartInHyperplane e (grassmannChartCoordinates e ((Matrix.of z).map (algebraMap K (Alg K)))) g := by
  let φ := algebraMap K (Alg K)
  let A := (Matrix.of z).map φ
  let P := A.submatrix id (e ∘ Sum.inl)
  let N := A.submatrix id (e ∘ Sum.inr)
  let h := g ∘ e ∘ Sum.inl
  let t := g ∘ e ∘ Sum.inr
  have unit : IsUnit P.det := by
    change IsUnit ((φ.mapMatrix ((Matrix.of z).submatrix id (e ∘ Sum.inl))).det)
    rw [← RingHom.map_det]
    exact hp.map φ
  have killed : P *ᵥ h + N *ᵥ t = 0 := by
    funext i
    have hv := hg (A.row i) (Submodule.subset_span ⟨z i, Submodule.subset_span (Set.mem_range_self i), rfl⟩)
    rw [dot, ← Equiv.sum_comp e, Fintype.sum_sum_type] at hv
    exact hv
  have eq := congrArg (fun v ↦ P⁻¹ *ᵥ v) killed
  simp only [Matrix.mulVec_add, Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P unit,
    Matrix.one_mulVec] at eq
  have normalized : (P⁻¹ * N) *ᵥ t = -h := eq_neg_of_add_eq_zero_right eq
  intro i
  simpa only [grassmannChartCoordinates, Equiv.symm_apply_apply, Matrix.mulVec, dotProduct, P, N, t, h,
    Pi.neg_apply, Function.comp_apply] using congrFun normalized i

end DimensionGrowth
