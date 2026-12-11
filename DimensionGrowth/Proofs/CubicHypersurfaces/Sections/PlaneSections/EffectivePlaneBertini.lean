/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneRuppertCertificate
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectivePlaneBertini
import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.ProjectedIntegralEquation
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.AffinePlaneBezout
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! Effective plane Bertini in an actual graph chart. A section of degree d
has coefficients of parameter degree at most d. The plane closedness
criterion gives a single principal open of degree at most (d(d+1)+1)d. -/

public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth

private theorem coefficient_bound_mul {k : Type} [Field k] {p : ℕ} (P Q : Poly (Poly k p) 2)
    {a b : ℕ} (hp : ∀ m, (P.coeff m).totalDegree ≤ a)
    (hq : ∀ m, (Q.coeff m).totalDegree ≤ b) (m) : ((P * Q).coeff m).totalDegree ≤ a+b := by
  classical
  rw [coeff_mul]
  exact totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul ..).trans (Nat.add_le_add (hp _) (hq _))

private theorem coefficient_bound_one {k : Type} [Field k] {p : ℕ} (m) :
    ((1 : Poly (Poly k p) 2).coeff m).totalDegree ≤ 0 := by
  rw [coeff_one]
  split <;> simp

private theorem coefficient_bound_substitution {k : Type} [Field k] {p n : ℕ}
    (F : Poly k n) (v : Fin n → Poly (Poly k p) 2)
    (small : ∀ j m, ((v j).coeff m).totalDegree ≤ 1) (m) :
    ((F.eval₂ (C.comp (C : k →+* Poly k p)) v).coeff m).totalDegree ≤ F.totalDegree := by
  classical
  have powBound (j : Fin n) (r : ℕ) : ∀ a, ((v j ^ r).coeff a).totalDegree ≤ r := by
    induction r with
    | zero => simpa only [pow_zero] using (coefficient_bound_one (k:=k) (p:=p))
    | succ r ih => simpa only [pow_succ] using (coefficient_bound_mul (v j ^ r) (v j) ih (small j))
  have prodBound (q : Fin n →₀ ℕ) (S : Finset (Fin n)) :
      ∀ a, ((∏ j ∈ S, v j ^ q j).coeff a).totalDegree ≤ ∑ j ∈ S, q j := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty,Finset.sum_empty] using (coefficient_bound_one (k:=k) (p:=p))
    | insert j S hj ih =>
      simpa only [Finset.prod_insert hj,Finset.sum_insert hj] using
        (coefficient_bound_mul (v j ^ q j) _ (powBound j (q j)) ih)
  rw [eval₂_eq, coeff_sum]
  apply totalDegree_finsetSum_le
  intro q hq
  rw [RingHom.comp_apply, coeff_C_mul]
  exact (totalDegree_mul ..).trans (by simpa only [totalDegree_C,zero_add] using
    ((prodBound q q.support m).trans (le_totalDegree hq)))

private theorem planeChart_family {k : Type} [Field k] [Infinite k] {s n : ℕ}
    (e : Fin 3 ⊕ Fin s ≃ Fin n) (F : Poly k n) :
    ∃ U : Poly (Poly k (3*s)) 2, U.totalDegree ≤ F.totalDegree ∧
      (∀ m, (U.coeff m).totalDegree ≤ F.totalDegree) ∧ ∀ W,
      map (eval W) U = firstChart 1 (linearPullback (chartSectionMap e W) F) := by
  let R := Poly k (3*s)
  let M := containedSpaceFrame e (X : Vec R (3*s))
  let Z : Fin 3 → Poly k 2 := Fin.cons 1 X
  let v (j : Fin n) : Poly R 2 := ∑ i, C (M i j) * map (C : k →+* R) (Z i)
  let U := F.eval₂ (C.comp (C : k →+* R)) v
  have md (i : Fin 3) (j : Fin n) : (M i j).totalDegree ≤ 1 := by
    obtain ⟨j,rfl⟩ := e.surjective j
    cases j with
    | inl a =>
      simp only [M,containedSpaceFrame,Matrix.of_apply,Function.comp_apply,Equiv.symm_apply_apply,
        Sum.elim_inl,Matrix.one_apply]
      split <;> simp
    | inr a =>
      simpa only [M,containedSpaceFrame,Matrix.of_apply,Function.comp_apply,Equiv.symm_apply_apply,
        Sum.elim_inr] using (TauCeti.totalDegree_X_le (finProdFinEquiv (i,a)) (R:=k))
  have zd (i : Fin 3) : (Z i).totalDegree ≤ 1 := by
    cases i using Fin.cases with
    | zero => simp [Z]
    | succ i => exact TauCeti.totalDegree_X_le i
  have xDegree (j) : (v j).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_mul ..).trans
    rw [totalDegree_C, zero_add]
    exact (Finset.sup_mono (support_map_subset _ _)).trans (zd i)
  have wd (j m) : ((v j).coeff m).totalDegree ≤ 1 := by
    simp only [v, coeff_sum, coeff_C_mul, coeff_map]
    apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_mul ..).trans
    change (M i j).totalDegree + (C ((Z i).coeff m) : Poly k (3*s)).totalDegree ≤ 1
    rw [totalDegree_C, Nat.add_zero]
    exact md i j
  have spaceDegree : U.totalDegree ≤ F.totalDegree := by
    simpa only [U,mul_one] using (totalDegree_eval₂_C_comp_le (D:=1) F (C : k →+* R) (fun i _ ↦ xDegree i))
  refine ⟨U,spaceDegree,coefficient_bound_substitution F v wd,?_⟩
  intro W
  apply MvPolynomial.funext
  intro x
  let φ := eval₂Hom (eval W) x
  have coeff (c : k) : φ (C (C c)) = c := by simp [φ]
  have zm (i : Fin 3) : φ (map (C : k →+* R) (Z i)) = (Fin.cons 1 x : Vec k 3) i := by
    cases i using Fin.cases <;> simp [Z,φ]
  have atM (i : Fin 3) (j : Fin n) : eval W (M i j) = containedSpaceFrame e W i j := by
    have val := congrArg (fun A : Matrix (Fin 3) (Fin n) k ↦ A i j)
      (containedSpaceFrame_map (eval W) e (X : Vec R (3*s)))
    simpa [M,Function.comp_def] using val
  have coordinate (j : Fin n) : φ (v j) = chartSectionMap e W (Fin.cons 1 x) j := by
    rw [← containedSpaceFrame_value]
    simp only [v, map_sum, map_mul, show ∀ c : R, φ (C c) = eval W c from fun c ↦ eval₂Hom_C ..,
      atM, zm]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm ..
  rw [firstChart_eval, eval_linearPullback, eval_map]
  change φ (F.eval₂ (C.comp (C : k →+* R)) v) = _
  rw [eval₂_comp_left, show φ.comp (C.comp (C : k →+* R)) = RingHom.id k from RingHom.ext coeff,
    show φ ∘ v = chartSectionMap e W (Fin.cons 1 x) from funext coordinate]
  rfl

/-- Every Grassmann graph chart of an integral projective hypersurface has
a good principal open cut out by a polynomial of degree at most d(d²+d+1),
uniformly in the field, the ambient dimension, and the given equation. -/
theorem projectivePlaneBertini_effectiveOpen {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {s n d : ℕ} (e : Fin 3 ⊕ Fin s ≃ Fin n) (F : Poly k n) (hom : F.IsHomogeneous d)
    (irr : Irreducible F) (degree : 2 ≤ d) :
    ∃ A : Poly k (3*s), A ≠ 0 ∧ A.totalDegree ≤ ((d+1)*d+1)*d ∧ ∀ W, eval W A ≠ 0 →
      Irreducible (linearPullback (chartSectionMap e W) F) ∧
        (linearPullback (chartSectionMap e W) F).totalDegree = d := by
  obtain ⟨t,rfl⟩ : ∃ t, d=t+1 := ⟨d-1,by omega⟩
  obtain ⟨W, _, good, _⟩ := projectivePlaneBertini_inOpen e F hom irr degree 1 one_ne_zero
  obtain ⟨U, spaceDegree, coeffDegree, spec⟩ := planeChart_family e F
  let G (w : Vec k (3*s)) := linearPullback (chartSectionMap e w) F
  have hG (w) : (G w).IsHomogeneous (t+1) := homogeneous_linearPullback _ hom
  have chartDegree := firstChart_degree_of_irreducible (hG W) good degree
  have chartIrr := firstChart_irreducible (hG W) good (by omega) chartDegree
  have fdeg := hom.totalDegree irr.ne_zero
  rw [fdeg] at spaceDegree coeffDegree
  obtain ⟨A, hit, cap, keep⟩ := planeRuppert_familyCertificate U t (t+1) spaceDegree coeffDegree W
    (spec W ▸ chartIrr) (spec W ▸ chartDegree)
  refine ⟨A, fun zero ↦ hit (zero ▸ map_zero _), cap, fun w hw ↦ ?_⟩
  obtain ⟨ir, full⟩ := keep w hw
  rw [spec] at ir full
  have recover := (homogenized_firstChart (hG w)).2
  change (firstChart 1 (G w)).totalDegree = t+1 at full
  rw [←full] at recover
  have integral : Irreducible (G w) := recover ▸ homogenized_irreducible ir
  exact ⟨integral,(hG w).totalDegree integral.ne_zero⟩

/-- The graph slopes can be chosen as ordinary nonnegative integers bounded
by d(d²+d+1), over any characteristic-zero field. Geometric irreducibility
is tested in its algebraic closure. -/
theorem geometricPlaneBertini_boundedGrid {k : Type} [Field k] [CharZero k] {s n d : ℕ}
    (e : Fin 3 ⊕ Fin s ≃ Fin n) (F : Poly k n) (form : geoForm d F) (degree : 2 ≤ d) :
    ∃ u : Fin (3*s) → Fin (((d+1)*d+1)*d+1),
      geoForm d (linearPullback (chartSectionMap e (fun j ↦ ((u j).val : k))) F) := by
  let ι := algebraMap k (Alg k)
  obtain ⟨A, na, cap, good⟩ := projectivePlaneBertini_effectiveOpen e (geometric F)
    (form.1.map ι) form.2 degree
  obtain ⟨u, hit⟩ := boundedPolynomialValue A na cap
  let w : Vec k (3*s) := fun j ↦ ((u j).val : k)
  have mapped : geometric (linearPullback (chartSectionMap e w) F) =
      linearPullback (chartSectionMap e (ι ∘ w)) (geometric F) := by
    change map ι (linearPullback _ F) = _
    rw [linearPullback_baseChange]
    apply congrArg (fun L : Vec (Alg k) 3 →ₗ[Alg k] Vec (Alg k) n ↦ linearPullback L (geometric F))
    apply LinearMap.toMatrix'.injective
    rw [Matrix.toMatrix'_mulVecLin]
    ext i j
    change ι (chartSectionMap e w (Pi.single j 1) i) = chartSectionMap e (ι ∘ w) (Pi.single j 1) i
    obtain ⟨i,rfl⟩ := e.surjective i
    cases i with
    | inl i => simp [chartSectionMap,chartVector,Pi.single_apply,apply_ite ι]
    | inr i => simp [chartSectionMap,chartVector,entryMatrix]
  refine ⟨u,homogeneous_linearPullback _ form.1,mapped ▸ ?_⟩
  simpa only [w,Function.comp_def,map_natCast] using (good _ hit).1

end DimensionGrowth
