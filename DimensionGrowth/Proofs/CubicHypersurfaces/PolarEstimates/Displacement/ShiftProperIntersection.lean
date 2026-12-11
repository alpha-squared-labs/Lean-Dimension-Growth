/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Funext

/-! A nonvertex displacement cuts the reduced cubic properly in every
residue characteristic. The polynomial identity is taken over the
algebraic closure before counting the original grid. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- A single translation preserving a homogeneous polynomial on a plane
forces its first polar to vanish on that plane. The displacement itself
may lie outside the plane. -/
theorem translationOnSubspace_polar {k : Type} [Field k] [Infinite k] {n d : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous d) (J : Submodule k (Vec k n)) (h : Vec k n)
    (shift : ∀ x ∈ J, eval (x+h) F = eval x F) :
    ∀ x ∈ J, eval x (polar F h) = 0 := by
  intro x hx
  obtain ⟨f,values,slope⟩ := affineLine_polar_evaluation F x h
  have const : f = Polynomial.C (eval x F) := by
    apply Polynomial.funext
    intro t
    rw [values,Polynomial.eval_C]
    by_cases nt : t=0
    · simp [nt]
    · have scaled : x+t • h = t • (t⁻¹ • x+h) := by rw [smul_add,smul_smul,mul_inv_cancel₀ nt,one_smul]
      rw [scaled,hom.eval_smul,shift _ (J.smul_mem _ hx),hom.eval_smul,← mul_assoc,← mul_pow,
        mul_inv_cancel₀ nt,one_pow,one_mul]
  simpa [const] using (slope 0).symm

/-- The translate of a homogeneous cubic with nonzero directional
derivative cannot contain the cubic as a factor. This holds even in
characteristics two and three. -/
theorem shiftCubic_not_dvd_translate {k : Type} [Field k] [Infinite k] {n : ℕ}
    (F : Poly k n) (h : Vec k n) (hom : F.IsHomogeneous 3) (nz : F ≠ 0)
    (nonvertex : polar F h ≠ 0) : ¬F ∣ affineTranslate h F := by
  rintro ⟨g,eq⟩
  have degree : F.totalDegree = 3 := hom.totalDegree nz
  have td := affineTranslate_degree h F
  have nonzero : affineTranslate h F ≠ 0 := by intro zero; rw [zero,totalDegree_zero,degree] at td; contradiction
  have ng : g ≠ 0 := right_ne_zero_of_mul (eq ▸ nonzero)
  rw [eq,totalDegree_mul_of_isDomain nz ng] at td
  have scalar := totalDegree_eq_zero_iff_eq_C.mp (show g.totalDegree=0 by omega)
  have homogeneous : (affineTranslate h F).IsHomogeneous 3 := by
    rw [eq,scalar,mul_comm]
    exact hom.C_mul _
  have same := (homogeneousComponent_eq_self homogeneous).symm.trans
    ((affineTranslate_cubicTop h degree).trans (homogeneousComponent_eq_self hom))
  have shift (x : Vec k n) : eval (x+h) F = eval x F := by rw [← affineTranslate_eval,same]
  apply nonvertex
  exact MvPolynomial.funext fun x ↦ (translationOnSubspace_polar hom ⊤ h (fun v _ ↦ shift v)
    x Submodule.mem_top).trans (map_zero _).symm

private theorem shiftPair_complexity {k : Type} [Field k] {n : ℕ} {F G : Poly k n}
    (df : F.totalDegree ≤ 3) (dg : G.totalDegree ≤ 3) :
    complexity {x | eval x F=0 ∧ eval x G=0} (max n 3) := by
  let U : Chart k n := ⟨[F,G],[]⟩
  refine ⟨le_max_left ..,[U],by simp,?_,?_⟩
  · simp only [List.mem_singleton,forall_eq]
    exact ⟨by simp [U],by simp [U,df,dg]⟩
  · ext; simp [U,Chart.carrier]

/-- On a coordinate grid of side L, the simultaneous equations cost
O(L^(n-2)), and each single equation costs O(L^(n-1)). The one
constant is uniform in the field, the cubic, the displacement and grid. -/
theorem shiftCubic_grid (n : ℕ) (hn : 2 ≤ n) : ∃ c ≥ (1:ℝ),
    ∀ (k : Type) [Field k] [IsAlgClosed k] (F : Poly k n) (h : Vec k n),
    F.IsHomogeneous 3 → Irreducible F → polar F h ≠ 0 → ∀ (G : Fin n → Finset k) (L : ℕ),
    1 ≤ L → (∀ i, (G i).card ≤ L) →
    CardBound ({x | eval x F=0 ∧ eval (x+h) F=0} ∩ gridSet G) (c*L^(n-2)) ∧
    CardBound ({x | eval x F=0} ∩ gridSet G) (c*L^(n-1)) ∧
    CardBound ({x | eval (x+h) F=0} ∩ gridSet G) (c*L^(n-1)) := by
  obtain ⟨c,grid⟩ := constructibleGrid_bound (max n 3) n
  refine ⟨max 1 c,le_max_left ..,?_⟩
  intro k _ _ F h hom irr nonvertex G L positive sides
  let f := affineTranslate h F
  have deg : f.totalDegree ≤ 3 := (affineTranslate_degree h F).le.trans hom.totalDegree_le
  have nf : f ≠ 0 := (affineTranslate_irreducible irr h).ne_zero
  have evalShift (x) : eval (x+h) F = eval x f := (affineTranslate_eval h x F).symm
  simp_rw [evalShift]
  have get (S : Set (Vec k n)) (a : ℕ) (hb : complexity S (max n 3)) (dim : dimAtMost S a) :
      CardBound (S ∩ gridSet G) (max 1 c*(L:ℝ)^a) :=
    (grid k S G a L positive hb dim sides).weaken (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  have single (P : Poly k n) (degree : P.totalDegree ≤ 3) (np : P ≠ 0) :
      CardBound ({x | eval x P=0} ∩ gridSet G) (max 1 c*L^(n-1)) := by
    have hc : complexity {x | eval x P=0} (max n 3) := by
      simpa only [and_self] using shiftPair_complexity degree degree
    apply get _ _ hc
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simpa only [Nat.succ_sub_one] using hypersurface_dimAtMost np
  refine ⟨get _ _ (shiftPair_complexity hom.totalDegree_le deg) ?_,single F hom.totalDegree_le irr.ne_zero,single f deg nf⟩
  rcases Set.eq_empty_or_nonempty {x | eval x F=0 ∧ eval x f=0} with empty|nonempty
  · exact Or.inl empty
  · obtain ⟨d,dim,le⟩ := properIntersection_dimension F f irr
      (shiftCubic_not_dvd_translate F h hom irr.ne_zero nonvertex) _ nonempty (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2)
    exact Or.inr ⟨d,dim,by exact_mod_cast (show d ≤ n-2 by omega)⟩

end DimensionGrowth
