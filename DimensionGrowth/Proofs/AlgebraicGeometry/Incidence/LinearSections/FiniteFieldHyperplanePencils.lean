/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldPointMultiplicity
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldQuadricCount

/-! Sum the restrictions to the parallel hyperplanes
`x₀ = t + w·x'` with a single rational choice of slope. Only a bounded
number of exceptional intercepts is allowed. Such an intercept costs one
ordinary hyperplane section of the original hypersurface. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

def parallelHyperplaneSlice {R : Type} [CommRing R] {r : ℕ}
    (w : Vec R r) (t : R) (F : Poly R (r+1)) : Poly R r :=
  aeval (Fin.cons (C t+∑ i,C (w i)*X i) X) F

theorem parallelHyperplaneSlice_map {R S : Type} [CommRing R] [CommRing S] {r : ℕ}
    (φ : R →+* S) (w : Vec R r) (t : R) (F : Poly R (r+1)) :
    map φ (parallelHyperplaneSlice w t F) = parallelHyperplaneSlice (φ ∘ w) (φ t) (map φ F) := by
  let L : Fin (r+1) → Poly R r := Fin.cons (C t+∑ i,C (w i)*X i) X
  have values : map φ ∘ L = Fin.cons (C (φ t)+∑ i,C ((φ ∘ w) i)*X i) X := by
    funext j
    cases j using Fin.cases <;> simp [L]
  exact (map_aeval_eq_aeval_map φ (map (σ:=Fin r) φ) (by ext; simp) F L).trans
    (congrArg (fun f ↦ aeval f (map φ F)) values)

theorem parallelHyperplaneSlice_eval {k : Type} [Field k] {r : ℕ}
    (w : Vec k r) (t : k) (F : Poly k (r+1)) (y : Vec k r) :
    eval y (parallelHyperplaneSlice w t F) = eval (Fin.cons (t+eval y (linForm w)) y) F := by
  change aeval (R:=k) y (aeval _ F) = aeval _ F
  rw [comp_aeval_apply]
  congr 2
  funext i
  cases i using Fin.cases <;> simp [linForm]

/-- A suitable pencil with at most D bad intercepts, uniformly over
finite fields. The dimension of the original hypersurface is n+1. -/
def finiteFieldParallelPencils (n δ : ℕ) : Prop :=
  ∃ (D : ℕ) (q₀ : ℝ), 1 ≤ q₀ ∧ ∀ (k : Type) [Field k] [Fintype k], q₀ ≤ Fintype.card k →
    ∀ F : Poly k ((n+1)+1), F.totalDegree = δ → Irreducible (geometric F) →
    ¬hasLinearDirection F → (∀ p, ¬pointOrderAtLeast F p (δ-1)) →
    ∃ (w : Vec k (n+1)) (bad : Finset k), bad.card ≤ D ∧ ∀ t ∉ bad,
      (parallelHyperplaneSlice w t F).totalDegree = δ ∧ Irreducible (geometric (parallelHyperplaneSlice w t F))

/-- Sum a single pencil over its own finite field. Only good fibres use
the sharper point estimate, so its characteristic restriction can be retained. -/
theorem finiteField_pencilPointBound {k : Type} [Field k] [Fintype k] (n δ D : ℕ) (degree : 2≤δ)
    (c b : ℝ) (cp : 0≤c) (bp : 0≤b) (F : Poly k ((n+1)+1)) (w : Vec k (n+1))
    (bad : Finset k) (num : bad.card ≤ D)
    (good : ∀ t ∉ bad, CardBound {x | eval x (parallelHyperplaneSlice w t F) = 0}
      (residueSize k^n+c*residueSize k^((n:ℝ)-1/2)))
    (exceptional : ∀ H : Poly k ((n+1)+1), H ≠ 0 → H.totalDegree < δ →
      CardBound {x | eval x F = 0 ∧ eval x H = 0} (b*residueSize k^((n+1)-1))) :
    let q := residueSize k
    CardBound {x | eval x F=0} (q^(n+1)+(c+D*b)*q^(((n+1:ℕ):ℝ)-1/2)) := by
  classical
  intro q
  let L := linForm w
  let level (x : Vec k ((n+1)+1)) := x 0-eval (Fin.tail x) L
  let fibre (t : k) := {x | eval x F = 0 ∧ level x=t}
  let H (t : k) : Poly k ((n+1)+1) := X 0 - rename Fin.succ L - C t
  have cut (t : k) (x : Vec k ((n+1)+1)) : eval x (H t) = level x-t := by
    simp only [H,level,map_sub,eval_X,eval_C,eval_rename,Fin.tail_def,Function.comp_def]
  have size : 1 ≤ q := by dsimp only [q,residueSize]; exact_mod_cast (Fintype.card_pos (α:=k))
  have qp : 0 < q := zero_lt_one.trans_le size
  have weak (t : k) : CardBound (fibre t) (b*q^n) := by
    have nz : H t ≠ 0 := by
      intro z
      have test := cut t (Fin.cons (t+1) 0)
      rw [z,map_zero] at test
      simp [level,L,linForm] at test
    have lin : L.IsHomogeneous 1 := IsHomogeneous.sum _ _ 1 fun i _ ↦ isHomogeneous_C_mul_X (w i) i
    have hd : (H t).totalDegree ≤ 1 := (totalDegree_sub_C_le ..).trans ((totalDegree_sub ..).trans
      (max_le (by simp) ((totalDegree_rename_le ..).trans lin.totalDegree_le)))
    have est := exceptional (H t) nz (hd.trans_lt (by omega))
    apply (by simpa only [Nat.add_sub_cancel,residueSize,q] using est : CardBound _ (b*q^n)).subset
    exact fun x hx ↦ ⟨hx.1,(cut t x).trans (sub_eq_zero.mpr hx.2)⟩
  have strong (t : k) (ht : t ∉ bad) : CardBound (fibre t) (q^n+c*q^((n:ℝ)-1/2)) := by
    have est := good t ht
    have coords (x) (hx : x ∈ fibre t) : Fin.cons (t+eval (Fin.tail x) L) (Fin.tail x) = x := by
      rw [show t+eval (Fin.tail x) L=x 0 from (sub_eq_iff_eq_add.mp hx.2).symm,Fin.cons_self_tail]
    refine ⟨Set.toFinite _,(Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn Fin.tail ?_ ?_ est.1)).trans est.2⟩
    · intro x hx
      change eval (Fin.tail x) (parallelHyperplaneSlice w t F) = 0
      rw [parallelHyperplaneSlice_eval,show _=x from coords x hx]
      exact hx.1
    · intro x hx y hy eq
      rw [←coords x hx,←coords y hy,eq]
  let A := {x | eval x F = 0 ∧ level x ∉ bad}
  let B := {x | eval x F = 0 ∧ level x ∈ bad}
  have goodIndex : CardBound {t:k | t ∉ bad} q := by
    refine ⟨Set.toFinite _,Nat.cast_le.mpr ?_⟩
    simpa only [Set.ncard_univ,Nat.card_eq_fintype_card] using Set.ncard_le_ncard (Set.subset_univ {t:k | t ∉ bad})
  have badIndex : CardBound (bad:Set k) D := ⟨bad.finite_toSet,by simpa using num⟩
  have a := cardBound_of_set_cover goodIndex A (fun t ↦ fibre t.1)
    (fun x hx ↦ ⟨⟨level x,hx.2⟩,hx.1,rfl⟩) (by positivity) (fun t ↦ strong t.1 t.2)
  have bnd := cardBound_of_set_cover badIndex B (fun t ↦ fibre t.1)
    (fun x hx ↦ ⟨⟨level x,hx.2⟩,hx.1,rfl⟩) (by positivity) (fun t ↦ weak t.1)
  have cover : {x | eval x F = 0} ⊆ A ∪ B := by
    intro x hx
    by_cases h : level x ∈ bad
    · exact Or.inr ⟨hx,h⟩
    · exact Or.inl ⟨hx,h⟩
  apply ((a.union bnd).subset cover).weaken
  have shift : q^(((n+1:ℕ):ℝ)-1/2) = q*q^((n:ℝ)-1/2) := by
    calc
      _ = q^((1:ℝ)+((n:ℝ)-1/2)) := by push_cast; congr 1; ring
      _ = _ := by rw [Real.rpow_add qp,Real.rpow_one]
  have low : q^n ≤ q^(((n+1:ℕ):ℝ)-1/2) := by
    rw [←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le size
    push_cast
    linarith
  rw [shift] at low
  rw [pow_succ,shift]
  nlinarith only [mul_le_mul_of_nonneg_left low (mul_nonneg (Nat.cast_nonneg D) bp)]

/-- An affine hypersurface in the pencil class inherits leading coefficient
one from dimension n. Even a reducible exceptional fibre has O(q^n) points. -/
theorem finiteFieldCountAt_of_parallelPencils (n δ : ℕ) (degree : 2 ≤ δ)
    (previous : finiteFieldHypersurfaceCountAt n δ) (pencils : finiteFieldParallelPencils n δ) :
    finiteFieldHypersurfaceCountAt (n+1) δ := by
  classical
  apply finiteFieldCountAt_of_projectionCases n δ degree previous
  obtain ⟨c,u,cp,uone,lower⟩ := previous
  obtain ⟨D,v,vone,choosePencil⟩ := pencils
  obtain ⟨b,bp,exceptional⟩ := finiteFieldProperIntersection_count (n+1) δ
  refine ⟨c+D*b,max u v,by positivity,uone.trans (le_max_left ..),?_⟩
  intro k _ _ large F deg irr linear centre q
  obtain ⟨w,bad,num,good⟩ := choosePencil k ((le_max_right ..).trans large) F deg irr linear centre
  exact finiteField_pencilPointBound n δ D degree c b cp bp F w bad num
    (fun t ht ↦ lower k ((le_max_left ..).trans large) _ (good t ht).1 (good t ht).2)
    (fun H nz hd ↦ exceptional k F H irr deg.le nz (hd.trans_eq deg.symm))

end DimensionGrowth
