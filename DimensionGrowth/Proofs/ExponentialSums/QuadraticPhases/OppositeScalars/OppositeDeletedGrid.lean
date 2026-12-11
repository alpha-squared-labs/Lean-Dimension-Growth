/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftHyperplanes
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.DeletedEndpointBox
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-! On each actual deleted hyperplane, a shift of cubic Hessian rank
at least three cuts the equality of the two cubic values properly. -/

public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem pairComplexity {k : Type} [Field k] {n : ℕ} {P D : Poly k n}
    (dp : P.totalDegree≤3) (dd : D.totalDegree≤3) :
    complexity {x | eval x P=0 ∧ eval x D=0} (max n 3) := by
  let U : Chart k n := ⟨[P,D],[]⟩
  refine ⟨le_max_left ..,[U],by simp,?_,?_⟩
  · simp only [List.mem_singleton,forall_eq]
    exact ⟨by simp [U],by simp [U,dp,dd]⟩
  · ext x; simp [U,Chart.carrier]

private theorem hyperplaneShiftGrid (n : ℕ) (hn : 2≤n) : ∃ C ≥ (1:ℝ),
    ∀ (k : Type) [Field k] [IsAlgClosed k] (F : Poly k n), F.IsHomogeneous 3 →
      ∀ (h : Vec k n) (U : Submodule k (Vec k n)), finrank k U+1=n →
      ∀ (G : Fin n → Finset k) (L : ℕ), 1≤L → (∀ i,(G i).card≤L) →
        CardBound ((U : Set _) ∩ gridSet G) (C*L^(n-1)) ∧
        (3≤(hessian F h).rank →
          CardBound ({x∈U | eval (x+h) F=eval x F} ∩ gridSet G) (C*L^(n-2))) := by
  obtain ⟨c,grid⟩ := constructibleGrid_bound (max n 3) n
  refine ⟨max 1 c,le_max_left ..,?_⟩
  intro k _ _ F hom h U dim G L pos sides
  have proper : U≠⊤ := by intro eq; rw [eq,finrank_top,finrank_fin_fun] at dim; omega
  obtain ⟨l,nl,ker⟩ := U.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr proper)
  let P := functionalPolynomial l
  let D := affineTranslate h F-F
  have np : P≠0 := fun eq ↦ nl (LinearMap.ext fun x ↦
    (eval_functionalPolynomial l x).symm.trans (show eval x P=0 by rw [eq,map_zero]))
  have d1 := (functionalPolynomial_hom l).totalDegree np
  have dp : P.totalDegree≤3 := d1.le.trans (by decide)
  have irr : Irreducible P := irreducible_of_totalDegree_eq_one d1 (by
    intro a da; apply isUnit_iff_ne_zero.mpr
    rintro rfl; exact np (MvPolynomial.ext P 0 fun v ↦ by simpa using da v))
  have dd : D.totalDegree≤3 := (totalDegree_sub ..).trans
    (max_le ((affineTranslate_degree h F).le.trans hom.totalDegree_le) hom.totalDegree_le)
  have value (x) : eval x D=eval (x+h) F-eval x F := by rw [show D=affineTranslate h F-F from rfl,map_sub,affineTranslate_eval]
  have vanish (x) (hx : x∈U) : eval x P=0 := (eval_functionalPolynomial l x).trans (ker hx)
  have count (S : Set (Vec k n)) (j : ℕ) (complex : complexity S (max n 3)) (dimS : dimAtMost S j) :
      CardBound (S ∩ gridSet G) (max 1 c*(L:ℝ)^j) :=
    (grid k S G j L pos complex dimS sides).weaken (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  constructor
  · have cd : complexity {x | eval x P=0} (max n 3) := by simpa only [and_self] using pairComplexity dp dp
    have dm : dimAtMost {x | eval x P=0} ((n-1:ℕ):ℤ) := by
      obtain ⟨m,eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
      subst n
      simpa only [Nat.succ_sub_one] using hypersurface_dimAtMost np
    exact (count _ _ cd dm).subset fun x hx ↦ ⟨vanish _ hx.1,hx.2⟩
  · intro rank
    have properCut : ¬P∣D := by
      rintro ⟨a,product⟩
      have same (x) (hx : x∈U) : eval (x+h) F=eval x F := by
        apply sub_eq_zero.mp
        rw [←value,product,map_mul,vanish _ hx,zero_mul]
      have := cubicHyperplaneTranslation_rank hom U dim h same
      omega
    let Z := {x | eval x P=0 ∧ eval x D=0}
    have dm : dimAtMost Z ((n-2:ℕ):ℤ) := by
      rcases Z.eq_empty_or_nonempty with empty|nonempty
      · exact Or.inl empty
      · obtain ⟨d,exactDim,upper⟩ := properIntersection_dimension P D irr properCut Z nonempty
          (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2)
        exact Or.inr ⟨d,exactDim,by exact_mod_cast (show d≤n-2 by omega)⟩
    exact (count Z _ (pairComplexity dp dd) dm).subset fun x hx ↦
      ⟨⟨vanish _ hx.1.1,(value _).trans (sub_eq_zero.mpr hx.1.2)⟩,hx.2⟩

/-- For a whole admissible endpoint open, both grid bounds have constants
fixed before the residue field, the cubic, the displacement and the open.
The high-rank bound gains one further power of the grid side. -/
theorem oppositeDeleted_grid (n b : ℕ) (hn : 2≤n) : ∃ C ≥ (1:ℝ),
    ∀ (k : Type) [Field k] [Fintype k] (F : Poly (Alg k) n), F.IsHomogeneous 3 →
      ∀ (H : Submodule (Alg k) (Vec (Alg k) n)) (O : Set (Vec (Alg k) n)), admissibleOpen H O b →
      ∀ (h : Vec (Alg k) n) (G : Fin n → Finset (Alg k)) (L : ℕ), 1≤L → (∀ i,(G i).card≤L) →
        CardBound ({x | x∉O} ∩ gridSet G) (C*L^(n-1)) ∧
        (3≤(hessian F h).rank →
          CardBound ({x | x∉O ∧ eval (x+h) F=eval x F} ∩ gridSet G) (C*L^(n-2))) := by
  obtain ⟨c,cp,grid⟩ := hyperplaneShiftGrid n hn
  refine ⟨((b:ℝ)+1)*c,one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg b)) cp,?_⟩
  intro k _ _ F hom H O adm h G L pos sides
  obtain ⟨_,V,_,len,planes,openEq,_⟩ := adm
  have face (x) (outside : x∉O) : ∃ i : Fin V.length,x∈V.get i := by
    have : ∃ U∈V,x∈U := by
      by_contra! all
      exact outside (openEq ▸ all)
    obtain ⟨U,mem,hit⟩ := this
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact ⟨i,hit⟩
  have each (i : Fin V.length) := grid (Alg k) F hom h (V.get i) (planes _ (List.get_mem ..)) G L pos sides
  have enlarge (j : ℕ) : (Fintype.card (Fin V.length):ℝ)*(c*L^j) ≤ ((b:ℝ)+1)*c*L^j := by
    rw [Fintype.card_fin,mul_assoc]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr len).trans (by linarith)) (by positivity)
  constructor
  · refine (cardBound_of_finite_cover _ (fun i : Fin V.length ↦ (V.get i : Set _) ∩ gridSet G) ?_
      (fun i ↦ (each i).1)).weaken (enlarge _)
    intro x hx
    obtain ⟨i,hi⟩ := face x hx.1
    exact ⟨i,hi,hx.2⟩
  · intro rank
    refine (cardBound_of_finite_cover _ (fun i : Fin V.length ↦ {x∈V.get i | eval (x+h) F=eval x F} ∩ gridSet G)
      ?_ (fun i ↦ (each i).2 rank)).weaken (enlarge _)
    intro x hx
    obtain ⟨i,hi⟩ := face x hx.1.1
    exact ⟨i,⟨hi,hx.1.2⟩,hx.2⟩

end DimensionGrowth
