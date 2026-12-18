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

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryFrameSpecialization
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeAffineLines
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints

/-! A bounded certificate for *unrestricted* three-column frames. The graph chart
provides a single witness, and the certificate is then taken on the whole matrix space.
The moving column can therefore encode every coefficient of the original form. -/
public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth
namespace SharpFrame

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


private def matrixOfEntries {k : Type} {n : ℕ} (W : Vec k (3*n)) (i : Fin 3) (j : Fin n) : k :=
  W (finProdFinEquiv (i,j))

private theorem frameFamily {k : Type} [Field k] [Infinite k] {n : ℕ}
    (F : Poly k n) :
    ∃ U : Poly (Poly k (3*n)) 2, U.totalDegree ≤ F.totalDegree ∧
      (∀ m, (U.coeff m).totalDegree ≤ F.totalDegree) ∧ ∀ W : Vec k (3*n),
      map (eval W) U = firstChart 1 (linearPullback (ternaryFrameMap (matrixOfEntries W)) F) := by
  let R := Poly k (3*n)
  let M := matrixOfEntries (n:=n) (X : Vec R (3*n))
  let Z : Fin 3 → Poly k 2 := Fin.cons 1 X
  let v (j : Fin n) : Poly R 2 := ∑ i, C (M i j) * map (C : k →+* R) (Z i)
  let U := F.eval₂ (C.comp (C : k →+* R)) v
  have md (i : Fin 3) (j : Fin n) : (M i j).totalDegree ≤ 1 := by
    exact TauCeti.totalDegree_X_le _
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
    change (M i j).totalDegree + (C ((Z i).coeff m) : Poly k (3*n)).totalDegree ≤ 1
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

  have atM (i : Fin 3) (j : Fin n) : eval W (M i j) = matrixOfEntries W i j := by
    simp [M,matrixOfEntries]
  have coordinate (j : Fin n) :
      φ (v j) = ternaryFrameMap (matrixOfEntries W) (Fin.cons 1 x) j := by
    simp only [v, map_sum, map_mul, show ∀ c : R, φ (C c) = eval W c from fun c ↦ eval₂Hom_C ..,
      atM, zm]
    rfl
  rw [firstChart_eval, eval_linearPullback, eval_map]
  change φ (F.eval₂ (C.comp (C : k →+* R)) v) = _
  rw [eval₂_comp_left, show φ.comp (C.comp (C : k →+* R)) = RingHom.id k from RingHom.ext coeff,
    show φ ∘ v = ternaryFrameMap (matrixOfEntries W) (Fin.cons 1 x) from funext coordinate]
  rfl


theorem frameCertificate {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {s n d : ℕ} (e : Fin 3 ⊕ Fin s ≃ Fin n) (F : Poly k n) (hom : F.IsHomogeneous d)
    (irr : Irreducible F) (degree : 2≤d) :
    ∃ A : Poly k (3*n), A ≠ 0 ∧ A.totalDegree ≤ ((d+1)*d+1)*d ∧
      ∀ M : Fin 3 → Vec k n, eval (ternaryFrameEntries M) A ≠ 0 →
        Irreducible (restricted F M) := by
  obtain ⟨t,rfl⟩ : ∃ t, d=t+1 := ⟨d-1,by omega⟩
  obtain ⟨w, _, goodChart, _⟩ := projectivePlaneBertini_inOpen e F hom irr degree 1 one_ne_zero
  let G (v : Vec k (3*n)) := linearPullback (ternaryFrameMap (matrixOfEntries v)) F
  have reconstruct (M : Fin 3 → Vec k n) : matrixOfEntries (ternaryFrameEntries M) = M := by
    funext i j; simp only [matrixOfEntries, ternaryFrameEntries, Equiv.symm_apply_apply]
  let W := ternaryFrameEntries (fun i j ↦ containedSpaceFrame e w i j)
  have eq : ternaryFrameMap (matrixOfEntries W) = chartSectionMap e w := by
    dsimp only [W]
    rw [reconstruct]
    apply LinearMap.ext
    intro x
    rw [← containedSpaceFrame_value]
    funext j
    change (∑ i, containedSpaceFrame e w i j*x i) = ∑ i, x i*containedSpaceFrame e w i j
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm ..
  have good : Irreducible (G W) := by dsimp only [G]; rwa [eq]
  obtain ⟨U, spaceDegree, coeffDegree, spec⟩ := frameFamily F
  have hG (w) : (G w).IsHomogeneous (t+1) := homogeneous_linearPullback _ hom
  have chartDegree := firstChart_degree_of_irreducible (hG W) good degree
  have chartIrr := firstChart_irreducible (hG W) good (by omega) chartDegree
  have fdeg := hom.totalDegree irr.ne_zero
  rw [fdeg] at spaceDegree coeffDegree
  obtain ⟨A, hit, cap, keep⟩ := planeRuppert_familyCertificate U t (t+1) spaceDegree coeffDegree W
    (spec W ▸ chartIrr) (spec W ▸ chartDegree)
  refine ⟨A, fun zero ↦ hit (zero ▸ map_zero _), cap, fun M hm ↦ ?_⟩
  let w := ternaryFrameEntries M
  have hw : eval w A ≠ 0 := hm
  obtain ⟨ir, full⟩ := keep w hw
  rw [spec] at ir full
  have recover := (homogenized_firstChart (hG w)).2
  change (firstChart 1 (G w)).totalDegree = t+1 at full
  rw [←full] at recover
  have integral : Irreducible (G w) := recover ▸ homogenized_irreducible ir
  dsimp only [G,w] at integral
  rw [reconstruct] at integral
  rwa [restricted_eq_linearPullback]

theorem injectiveOfIntegral {k : Type} [Field k] [CharZero k] {n d : ℕ}
    (F : Poly k n) (M : Fin 3 → Vec k n) (h : geoForm d (restricted F M)) (degree : 2 ≤ d) :
    Function.Injective (ternaryFrameMap M) := by
  let ι := algebraMap k (Alg k)
  let A := fun i ↦ ι ∘ M i
  have base : geometric (restricted F M) = linearPullback (ternaryFrameMap A) (geometric F) := by
    rw [restricted_eq_linearPullback]
    simp only [geometric,linearPullback_baseChange,ternaryFrameMap,Matrix.toMatrix'_mulVecLin]
    rfl
  rw [← LinearMap.ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have hz : ternaryFrameMap A (ι ∘ x) = 0 := by
    funext i
    have value := congrArg ι (congrFun hx i)
    simpa [A,ternaryFrameMap, Matrix.mulVec,dotProduct,Function.swap] using value
  have hv : (ι ∘ x) ∈ vertex (geometric (restricted F M)) := by
    rw [base]
    change polar _ _ = 0
    rw [polar_linearPullback,hz,show polar (geometric F) 0 = 0 by simp [polar],map_zero]
  have z := integralTernaryForm_noVertex (h.1.map ι) h.2 degree hv
  funext j
  exact ι.injective (by simpa using congrFun z j)

end SharpFrame
end DimensionGrowth
