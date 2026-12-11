/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.MaximalHessianKernel
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputFrame
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHyperplanes
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Algebra.MvPolynomial.Funext

/-! Maximal-rank centres can be chosen on finitely many prescribed
translates of a nonempty principal open. A single nonsingular binary
output has only two possible projective zero directions. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {n m : ℕ}

/-- All finitely many translates of one centre can meet the same
principal open and attain the global Hessian rank simultaneously. -/
theorem translated_maximalHessians [Infinite k] (F P : Poly k n) (nz : P ≠ 0)
    (u : Fin m → Vec k n) : ∃ x, ∀ i, eval (x+u i) P ≠ 0 ∧ ∀ z, (hessian F z).rank ≤ (hessian F (x+u i)).rank := by
  classical
  let ranks := Set.range (fun z ↦ (hessian F z).rank)
  obtain ⟨r,⟨p,rfl⟩,maximum⟩ := BddAbove.exists_isGreatest_of_nonempty
    (show BddAbove ranks from ⟨n,fun _ ⟨z,eq⟩ ↦ eq ▸ (hessian F z).rank_le_card_width.trans_eq (Fintype.card_fin _)⟩)
    (Set.range_nonempty _)
  obtain ⟨a,b,minor⟩ := (flagFrame_rank_iff_minor (hessian F p) _).mp le_rfl
  let Δ := (Matrix.of fun i j ↦ pderiv (a i) (pderiv (b j) F)).det
  have value (x) : eval x Δ = ((hessian F x).submatrix a b).det := (eval x).map_det _
  have nd : Δ ≠ 0 := fun h ↦ minor (by rw [← value,h,map_zero])
  let Q := P*Δ
  let shifted (i : Fin m) := aeval (R:=k) (fun j ↦ (X j : Poly k n) + C (u i j)) Q
  have atShift (x) (i) : eval x (shifted i) = eval (x+u i) Q := by
    change aeval (R:=k) x (aeval _ _) = _
    rw [comp_aeval_apply,aeval_eq_eval]
    simp [Pi.add_def]
  have allowed (i) : shifted i ≠ 0 := by
    intro empty
    apply mul_ne_zero nz nd
    apply MvPolynomial.funext
    intro x
    have eq := atShift (x-u i) i
    rw [empty,map_zero,sub_add_cancel] at eq
    exact eq.symm.trans (map_zero _).symm
  have nonzero : ∏ i, shifted i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ allowed i
  obtain ⟨x,ok⟩ : ∃ x, eval x (∏ i, shifted i) ≠ 0 := by
    by_contra! vanish
    exact nonzero (MvPolynomial.funext fun z ↦ (vanish z).trans (map_zero _).symm)
  rw [map_prod] at ok
  refine ⟨x,fun i ↦ ?_⟩
  have test := Finset.prod_ne_zero_iff.mp ok i (Finset.mem_univ i)
  rw [atShift,show Q = P*Δ from rfl,map_mul,value] at test
  exact ⟨left_ne_zero_of_mul test,fun z ↦ (maximum (Set.mem_range_self z)).trans
    ((flagFrame_rank_iff_minor _ _).mpr ⟨a,b,right_ne_zero_of_mul test⟩)⟩

/-- Polarizing a single output gives its actual tensor on the
hyperplane over the geometric field, including the original radical. -/
theorem binaryOutput_polarPair [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {S H : Submodule k (Vec k n)} (L : H →ₗ[k] Vec k 2) (φ : S →ₗ[k] k) (Q : Mat k 2) (sym : Q.IsSymm)
    (output : ∀ (s : S) (t : H), eval t.val (polar F s.val)=φ s * quad Q (L t)) (s : S) (x y : H) :
    x.val ⬝ᵥ hessian F s.val *ᵥ y.val = (2*φ s)*(L x ⬝ᵥ Q *ᵥ L y) := by
  obtain ⟨f,extL⟩ := L.exists_extend
  let B := f.toMatrix'
  have extB (t : H) : B *ᵥ t.val = L t := (f.toMatrix'_mulVec _).trans (DFunLike.congr_fun extL t)
  rw [← extB,← extB]
  apply polarize_restricted_quadratic _ (hessian_isSymm F _) H B Q sym (2*φ s) _ x.val x.property y.val y.property
  intro t ht
  rw [show B *ᵥ t=L ⟨t,ht⟩ from extB ⟨t,ht⟩,← cubicHessianMap_apply hom]
  change quad (quadricHessian k n (polar F s.val)) t=_
  rw [(quadricHessian_spec (cubicPolar_homogeneous hom s.val)).2.2 t,output s ⟨t,ht⟩]
  change 2*(φ s*(L _ ⬝ᵥ Q *ᵥ L _))=_
  ring

/-- Three nonzero isotropic vectors of a nonsingular binary quadratic
give two vectors on the same line. -/
theorem binaryIsotropic_repeatedLine [IsAlgClosed k] [CharZero k] (Q : Mat k 2) (sym : Q.IsSymm) (det : Q.det ≠ 0)
    (u : Fin 3 → Vec k 2) (nz : ∀ i, u i ≠ 0) (van : ∀ i, quad Q (u i) = 0) :
    ∃ i j, i ≠ j ∧ ∃ c : k, c ≠ 0 ∧ c • u j = u i := by
  let P : Poly k 2 := ∑ i, ∑ j, C (Q i j) * X i * X j
  have ev (t) : eval t P = quad Q t := by
    simp only [P,map_sum,map_mul,eval_C,eval_X,quad,dot,dotProduct,mulVec,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have deg : P.IsHomogeneous 2 := IsHomogeneous.sum _ _ _ fun i _ ↦ IsHomogeneous.sum _ _ _ fun j _ ↦
    ((isHomogeneous_X k i).C_mul (Q i j)).mul (isHomogeneous_X k j)
  have nonzero : P ≠ 0 := by
    intro zero
    have diag (t) : quad Q t=0 := by rw [← ev,zero,map_zero]
    have bil (x y) : x ⬝ᵥ Q *ᵥ y = 0 := by
      have d := diag (x+y)
      change (x+y) ⬝ᵥ Q *ᵥ (x+y)=0 at d
      rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,sym.dotProduct_mulVec_comm (x:=y) (y:=x),
        show x ⬝ᵥ Q *ᵥ x=0 from diag x,show y ⬝ᵥ Q *ᵥ y=0 from diag y] at d
      linear_combination d/2
    have z : Q=0 := Matrix.ext fun i j ↦ by simpa using bil (Pi.single i 1) (Pi.single j 1)
    exact det (z ▸ Matrix.det_zero)
  obtain ⟨Z,T,cover⟩ := quadricHyperplane_alternatives nonzero deg.totalDegree_le
  let U (i) := k ∙ u i
  have two (i) : (U i : Set _) = Z ∨ (U i : Set _) = T := by
    apply cover (U i) (finrank_span_singleton (nz i))
    rintro _ hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [deg.eval_smul,ev,van,mul_zero]
  have pair : ∃ i j, i ≠ j ∧ U i=U j := by
    by_cases a : U 0=U 1
    · exact ⟨0,1,by decide,a⟩
    by_cases b : U 0=U 2
    · exact ⟨0,2,by decide,b⟩
    refine ⟨1,2,by decide,?_⟩
    apply SetLike.coe_injective
    have h := two 0
    have h' := two 1
    have h'' := two 2
    have n1 : (U 0 : Set (Vec k 2)) ≠ (U 1 : Set (Vec k 2)) := fun e ↦ a (SetLike.coe_injective e)
    have n2 : (U 0 : Set (Vec k 2)) ≠ (U 2 : Set (Vec k 2)) := fun e ↦ b (SetLike.coe_injective e)
    grind
  obtain ⟨i,j,ne,eq⟩ := pair
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (show u i ∈ U j from eq ▸ Submodule.mem_span_singleton_self _)
  exact ⟨i,j,ne,c,fun z ↦ nz i (by simpa [z] using hc.symm),hc⟩

end DimensionGrowth
