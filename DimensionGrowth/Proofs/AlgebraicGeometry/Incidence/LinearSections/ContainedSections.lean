/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.HypersurfaceFrames
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! Four-dimensional subspaces through a fixed vector on a Grassmann chart.
Three evaluations in independent row blocks bound the dimension of the family. -/

public noncomputable section
open MvPolynomial Matrix
open scoped BigOperators
namespace DimensionGrowth

variable {k : Type} [Field k]

private def blockIndex {s : ℕ} : Fin 3 → Fin s → Fin (s+(s+s)) :=
  ![Fin.castAdd (s+s), Fin.natAdd s ∘ Fin.castAdd s, Fin.natAdd s ∘ Fin.natAdd s]

/-- Fix the row corresponding to a marked vector. After a change of
pivot basis the other three rows can be counted on separate loci. -/
theorem pointedSection_dimension [IsAlgClosed k] {n s d : ℕ} (e : Fin 4 ⊕ Fin s ≃ Fin n)
    (x : Vec k n) (hx : x ≠ 0) (Z : Set (Vec k (4*s)))
    (contains : ∀ W ∈ Z, x ∈ chartSection e W)
    (charts : ∀ p, x (e (.inl p)) ≠ 0 → ∃ (B : Matrix (Fin 4) (Fin 4) k) (U : Fin 3 → Chart k s),
      B p = x ∘ e ∘ Sum.inl ∧ IsUnit B.det ∧ (∀ a, dimAtMost (U a).carrier (d:ℤ)) ∧
      ∀ W ∈ Z, ∀ a : Fin 3, (B * entryMatrix W) (p.succAbove a) ∈ (U a).carrier) :
    dimAtMost Z ((d+(d+d):ℕ):ℤ) := by
  classical
  rcases Z.eq_empty_or_nonempty with empty | ⟨W₀,h₀⟩
  · exact Or.inl empty
  let H := x ∘ e ∘ Sum.inl
  obtain ⟨p,hp⟩ : ∃ p, H p ≠ 0 := by
    by_contra! all
    apply hx
    funext j
    obtain ⟨j,rfl⟩ := e.surjective j
    cases j with
    | inl j => exact all j
    | inr j =>
      have eq := contains W₀ h₀ j
      change (∑ i, H i * _) = _ at eq
      simpa [all] using eq.symm
  obtain ⟨B,U,pivot,unit,hd,rows⟩ := charts p hp
  let T := {t : Vec k (s+(s+s)) | ∀ a : Fin 3, t ∘ blockIndex a ∈ (U a).carrier}
  have dim : dimAtMost T ((d+(d+d):ℕ):ℤ) := by
    apply dimAtMost_subset _ ((U 0).product_dimension _ (hd 0) ((U 1).product_dimension (U 2) (hd 1) (hd 2)))
    intro t ht
    exact (Chart.product_mem ..).mpr ⟨ht 0,(Chart.product_mem ..).mpr ⟨ht 1,ht 2⟩⟩
  let row (i : Fin 4) (j : Fin s) : Poly k ((s+(s+s))+0) :=
    Fin.insertNth (α := fun _ : Fin 4 ↦ Poly k ((s+(s+s))+0)) p (C (x (e (.inr j))))
      (fun a ↦ X ((blockIndex a j).castAdd 0)) i
  let pol (a : Fin (4*s)) : Poly k ((s+(s+s))+0) :=
    let q := finProdFinEquiv.symm a
    ∑ i : Fin 4, C (B⁻¹ q.1 i) * row i q.2
  have sub : Z ⊆ parametrizedImage T pol := by
    intro W hw
    have hxW := contains W hw
    let M := B * entryMatrix W
    let t := Fin.append (M (p.succAbove 0)) (Fin.append (M (p.succAbove 1)) (M (p.succAbove 2)))
    have parts (a : Fin 3) : t ∘ blockIndex a = M (p.succAbove a) := by
      fin_cases a <;> funext j <;> simp [blockIndex, t, Function.comp_def, -Fin.natAdd_eq_addNat]
    have ht : t ∈ T := by
      intro a
      rw [parts a]
      exact rows W hw a
    have atPivot (j : Fin s) : M p j = x (e (.inr j)) := by
      simpa only [M, Matrix.mul_apply, pivot, H, Function.comp_apply, entryMatrix, Matrix.of_apply] using hxW j
    have values (i : Fin 4) (j : Fin s) : eval (Fin.append t Fin.elim0) (row i j) = M i j := by
      by_cases eq : i = p
      · subst i
        simpa only [row, Fin.insertNth_apply_same, eval_C] using (atPivot j).symm
      obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq eq
      simpa only [row, Fin.insertNth_apply_succAbove, eval_X, Fin.append_left, Function.comp_apply] using congrFun (parts a) j
    refine ⟨t, ht, Fin.elim0, funext fun l ↦ ?_⟩
    obtain ⟨⟨i,j⟩, rfl⟩ := finProdFinEquiv.surjective l
    have inv : B⁻¹ * M = entryMatrix W := Matrix.nonsing_inv_mul_cancel_left B (entryMatrix W) unit
    simpa only [pol, Equiv.symm_apply_apply, map_sum, map_mul, eval_C, values, Matrix.mul_apply,
      entryMatrix, Matrix.of_apply] using congrArg (fun A : Matrix (Fin 4) (Fin s) k ↦ A i j) inv
  apply dimAtMost_of_affineDim_le
  exact (affineDim_mono sub).trans ((parametrizedImage_dimension T pol).trans (by
    simpa only [Nat.cast_zero, add_zero] using affineDim_le_of_dimAtMost (d := d+(d+d)) dim))

/-- In Gr(4,4+s), containment in a proper hypersurface saves one
dimension on each of three free rows over a fixed nonzero vector. -/
theorem containedSection_dimension_general [IsAlgClosed k] {n s : ℕ} (e : Fin 4 ⊕ Fin (s+1) ≃ Fin n)
    (x : Vec k n) (hx : x ≠ 0) (F : Poly k n) (hn : F ≠ 0) :
    dimAtMost {W | x ∈ chartSection e W ∧ ∀ y ∈ chartSection e W, eval y F = 0} ((s+(s+s):ℕ):ℤ) := by
  apply pointedSection_dimension e x hx {W | x ∈ chartSection e W ∧ ∀ y ∈ chartSection e W, eval y F = 0} (fun _ h ↦ h.1)
  intro p hp
  obtain ⟨B,pivot,unit,good⟩ := hypersurfaceTestFrame e (x ∘ e ∘ Sum.inl) p hp F hn
  let Q (a : Fin 3) := chartTailPolynomial e (B (p.succAbove a)) F
  let U (a : Fin 3) : Chart k (s+1) := ⟨[Q a],[]⟩
  have mem (a) (v) : v ∈ (U a).carrier ↔ eval v (Q a) = 0 := by simp [U,Chart.carrier]
  refine ⟨B,U,pivot,unit,fun a ↦ dimAtMost_subset (fun v h ↦ (mem a v).mp h)
    (hypersurface_dimAtMost (d := s) (good _ (p.succAbove_ne a))),?_⟩
  intro W hw a
  apply (mem a _).mpr
  rw [show Q a = chartTailPolynomial e _ F from rfl, eval_chartTailPolynomial]
  exact hw.2 _ (chartVector_mem e W (B (p.succAbove a)))

theorem containedSection_dimension [IsAlgClosed k] (e : Fin 4 ⊕ Fin 2 ≃ Fin 6)
    (x : Vec k 6) (hx : x ≠ 0) (F : Poly k 6) (hn : F ≠ 0) :
    dimAtMost {W | x ∈ chartSection e W ∧ ∀ y ∈ chartSection e W, eval y F = 0} 3 :=
  containedSection_dimension_general e x hx F hn

end DimensionGrowth
