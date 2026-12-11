/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ContainedSections
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TangentPolarTests
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Algebra.MvPolynomial.Funext

/-! The three free rows in a tangent hyperplane satisfy both a linear
equation and a proper hypersurface equation when its restriction to the
hyperplane is nonzero. All choices here are geometric. -/

public noncomputable section
open Module MvPolynomial Matrix
open scoped Matrix
namespace DimensionGrowth

private theorem affineLinear_irreducible {k : Type} [Field k] {r : ℕ} (a : k) (g : Vec k r)
    (j : Fin r) (ng : g j ≠ 0) : Irreducible (C a + linForm g) := by
  let L := C a + linForm g
  have degree : L.totalDegree ≤ 1 := (totalDegree_add ..).trans (max_le (by simp)
    (totalDegree_finsetSum_le fun _ _ ↦ (totalDegree_mul ..).trans (by simp)))
  have one : L.totalDegree = 1 := by
    by_contra ne
    have const := totalDegree_eq_zero_iff_eq_C.mp (show L.totalDegree = 0 by omega)
    have eq : eval (Pi.single j 1) L = eval 0 L := by rw [const]; simp
    apply ng
    simpa [L,linForm,Pi.single_apply,mul_ite] using eq
  have nz : L ≠ 0 := fun zero ↦ by simp [zero] at one
  change Irreducible L
  exact irreducible_of_totalDegree_eq_one one (by
    intro c hc; apply isUnit_iff_ne_zero.mpr
    rintro rfl; exact nz (MvPolynomial.ext L 0 fun t ↦ by simpa using hc t))

/-- For fixed x and a hyperplane through x, a polynomial nonzero
on the hyperplane saves one further dimension on each free chart row. -/
theorem tangentContainedSection_dimension {k : Type} [Field k] [IsAlgClosed k] {n s : ℕ}
    (e : Fin 4 ⊕ Fin (s+2) ≃ Fin n) (x g : Vec k n) (nx : x ≠ 0) (ng : g ≠ 0)
    (Q : Poly k n) (witness : ∃ v, dot v g = 0 ∧ eval v Q ≠ 0) :
    dimAtMost {W | x ∈ chartSection e W ∧ chartInHyperplane e W g ∧ ∀ y ∈ chartSection e W, eval y Q = 0}
      ((s+(s+s):ℕ):ℤ) := by
  classical
  let Z := {W | x ∈ chartSection e W ∧ chartInHyperplane e W g ∧ ∀ y ∈ chartSection e W, eval y Q = 0}
  change dimAtMost Z _
  rcases Z.eq_empty_or_nonempty with empty | ⟨W₀,h₀⟩
  · exact Or.inl empty
  obtain ⟨j,hj⟩ : ∃ j, g (e (.inr j)) ≠ 0 := by
    by_contra! zero
    apply ng
    funext i
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i with
    | inr j => exact zero j
    | inl i =>
      have eq := h₀.2.1 i
      simpa [zero] using eq.symm
  let a := e (.inr j)
  let f := (g a)⁻¹ • tangentDirectionMap g a
  have fix (v : Vec k n) (hv : dot v g = 0) : f v = v := by
    change (g a)⁻¹ • tangentDirectionMap g a v = v
    rw [tangentDirectionMap_apply,hv,zero_smul,sub_zero,smul_smul,inv_mul_cancel₀ hj,one_smul]
  have orth (v : Vec k n) : dot (f v) g = 0 := by
    change ((g a)⁻¹ • tangentDirectionMap g a v) ⬝ᵥ g = 0
    rw [smul_dotProduct,show tangentDirectionMap g a v ⬝ᵥ g = 0 from tangentDirection_orthogonal g a v,smul_zero]
  have pivot (v : Vec k n) (i : Fin 4) : f v (e (.inl i)) = v (e (.inl i)) := by
    have neq : e (.inl i) ≠ a := fun eq ↦ Sum.inl_ne_inr (e.injective eq)
    have ha : g a ≠ 0 := hj
    simp [f,tangentDirectionMap_apply,Pi.single_eq_of_ne neq,smul_eq_mul,ha]
  let P := linearPullback f Q
  have np : P ≠ 0 := by
    obtain ⟨v,hv,nz⟩ := witness
    intro zero
    apply nz
    rw [← fix v hv, ← eval_linearPullback, show linearPullback f Q = 0 from zero,map_zero]
  let G := g ∘ e ∘ Sum.inr
  let A (h : Vec k 4) := C (dot h (g ∘ e ∘ Sum.inl)) + linForm G
  have linear (h : Vec k 4) (u : Vec k (s+2)) : eval u (A h) = dot (chartVector e h u) g := by
    change _ = ∑ i, chartVector e h u i * g i
    rw [← Equiv.sum_comp e,Fintype.sum_sum_type]
    simp [A,G,linForm,dot,chartVector,mul_comm]
  apply pointedSection_dimension e x nx Z (fun _ h ↦ h.1)
  intro p hp
  obtain ⟨B,bp,invertible,test⟩ := hypersurfaceTestFrame e (x ∘ e ∘ Sum.inl) p hp P np
  let row (i : Fin 3) := B (p.succAbove i)
  let R (i : Fin 3) := chartTailPolynomial e (row i) Q
  let U (i : Fin 3) : Chart k (s+2) := ⟨[A (row i),R i],[]⟩
  have mem (i) (v) : v ∈ (U i).carrier ↔ eval v (A (row i)) = 0 ∧ eval v (R i) = 0 := by simp [U,Chart.carrier]
  have proper (i : Fin 3) : ¬ A (row i) ∣ R i := by
    have ntest := test _ (p.succAbove_ne i)
    obtain ⟨t,nt⟩ : ∃ t, eval t (chartTailPolynomial e (row i) P) ≠ 0 := by
      by_contra! z; exact ntest (MvPolynomial.funext fun v ↦ (z v).trans (map_zero _).symm)
    let y := chartVector e (row i) t
    let v := f y
    let u := v ∘ e ∘ Sum.inr
    have piv : v ∘ e ∘ Sum.inl = row i := by
      funext l
      exact (pivot y l).trans (by simp [y,chartVector])
    have eq : chartVector e (row i) u = v := by rw [← piv]; exact chartVector_parts e v
    have onA : eval u (A (row i)) = 0 := (linear _ _).trans (eq ▸ orth y)
    have onQ : eval v Q ≠ 0 := by
      rwa [eval_chartTailPolynomial,show P = linearPullback f Q from rfl,eval_linearPullback] at nt
    rintro ⟨D,hd⟩
    apply onQ
    rw [← eq, ← eval_chartTailPolynomial, show chartTailPolynomial e (row i) Q = R i from rfl,
      hd,map_mul,onA,zero_mul]
  have dimension (i) : dimAtMost (U i).carrier (s:ℤ) := by
    rcases (U i).carrier.eq_empty_or_nonempty with empty | ex
    · exact Or.inl empty
    obtain ⟨d,hd,le⟩ := properIntersection_dimension _ _ (affineLinear_irreducible _ G j hj) (proper i) _ ex
      (fun v hv ↦ ((mem i v).mp hv).1) (fun v hv ↦ ((mem i v).mp hv).2)
    exact Or.inr ⟨d,hd,by omega⟩
  refine ⟨B,U,bp,invertible,dimension,?_⟩
  intro W hW i
  apply (mem i _).mpr
  rw [linear,show R i = chartTailPolynomial e (row i) Q from rfl,eval_chartTailPolynomial]
  have inside := chartVector_mem e W (row i)
  exact ⟨(chartInHyperplane_iff ..).mp hW.2.1 _ inside,hW.2.2 _ inside⟩

end DimensionGrowth
