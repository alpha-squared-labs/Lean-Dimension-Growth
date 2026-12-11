/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.OrdinaryTaylorExpansion
public import DimensionGrowth.Statements.Sources
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.DegreeDropHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.QuotientBoxIntersection
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-! Affine point bounds for a geometrically irreducible quadric over a finite
field. Projection from a smooth rational point separates the tangent hyperplane
from the directions meeting the quadric just once more. If all rational zeros
are singular, a direction on which the quadratic part is nonzero separates them. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- The integral Schwartz--Zippel bound on the full affine grid. -/
theorem finiteFieldPolynomial_zeroCard [Fintype k] (F : Poly k (n+1)) (nz : F ≠ 0) :
    {x : Vec k (n+1) | eval x F = 0}.ncard ≤ F.totalDegree * Fintype.card k ^ n := by
  classical
  let q := Fintype.card k
  let S := (Finset.univ : Finset (Vec k (n+1))).filter (fun x ↦ eval x F = 0)
  have pts : (S : Set _) = {x | eval x F = 0} := by ext; simp [S]
  rw [← pts, Set.ncard_coe_finset]
  have pos : 0 < q := Fintype.card_pos
  have z := schwartz_zippel_totalDegree nz (Finset.univ : Finset k)
  have grid : Fintype.piFinset (fun _ : Fin (n+1) ↦ (Finset.univ : Finset k)) = Finset.univ := by
    ext; simp
  rw [grid,Finset.card_univ] at z
  have qp : 0 < (q : ℚ≥0) := by exact_mod_cast pos
  have bound : S.card*q ≤ F.totalDegree*q^(n+1) := by
    exact_mod_cast (div_le_div_iff₀ (pow_pos qp _) qp).mp z
  exact le_of_mul_le_mul_right (bound.trans_eq (by rw [pow_succ, mul_assoc])) pos

private def quadricDifferential (F : Poly k n) (p : Vec k n) : Module.Dual k (Vec k n) :=
  Fintype.linearCombination k fun i ↦ eval p (pderiv i F)

private theorem translateDegree_le (p : Vec k n) (F : Poly k n) :
    (affineTranslate p F).totalDegree ≤ F.totalDegree :=
  (totalDegree_aeval_le (D := 1) F (fun i _ ↦ (totalDegree_add ..).trans
    (max_le (TauCeti.totalDegree_X_le _) (by simp)))).trans_eq (mul_one _)

/-- At a zero the line restriction is the sum of its differential and the
original degree-two part. This identity also holds in characteristic two. -/
private theorem quadric_lineValue (F : Poly k n) (deg : F.totalDegree ≤ 2) (p v : Vec k n)
    (hp : eval p F = 0) (t : k) :
    eval (t • v+p) F = t * quadricDifferential F p v +
      t^2 * eval v (homogeneousComponent 2 F) := by
  let G := affineTranslate p F
  have zero : G.coeff 0 = 0 := by
    simpa only [G,eval_zero,constantCoeff_eq,zero_add,hp] using affineTranslate_eval p 0 F
  have upper : G.totalDegree ≤ 2 := (translateDegree_le p F).trans deg
  have sum : ∑ j ∈ Finset.range 3, homogeneousComponent j G = G := by
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ upper)),sum_homogeneousComponent]
    intro i _ outside
    exact homogeneousComponent_eq_zero _ _ (by simpa using outside)
  have parts : G = homogeneousComponent 1 G + homogeneousComponent 2 G := by
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,homogeneousComponent_zero,
      zero,map_zero,zero_add] using sum.symm
  have linear : eval v (homogeneousComponent 1 G) = quadricDifferential F p v := by
    rw [show G = _ from rfl,translatedCubic_linearPart]
    simp [linForm,quadricDifferential,Fintype.linearCombination_apply,mul_comm]
  have top : eval v (homogeneousComponent 2 G) = eval v (homogeneousComponent 2 F) := by
    have line : aeval (fun i ↦ Polynomial.C (v i) * Polynomial.X) G =
        aeval (fun i ↦ Polynomial.C (p i) + Polynomial.C (v i) * Polynomial.X) F := by
      dsimp only [G,affineTranslate]
      rw [comp_aeval_apply]
      congr 1
      ext i
      simp [add_comm]
    rw [← coeff_aeval_C_mul_X,line]
    exact F.coeff_eval₂_C_add_C_mul_X_of_totalDegree_le (RingHom.id k) p v deg
  rw [← affineTranslate_eval,← show G = affineTranslate p F from rfl]
  conv_lhs => rw [parts]
  simp only [map_add,IsHomogeneous.eval_smul (homogeneousComponent_mem _ G),pow_one,linear,top]

/-- A translate of a geometrically irreducible nonlinear polynomial cannot
restrict identically to a hyperplane, even over a finite ground field. -/
theorem finiteField_hyperplaneRestriction_ne_zero (F : Poly k (n+1)) (deg : 1 < F.totalDegree)
    (irr : Irreducible (geometric F)) (p : Vec k (n+1)) (U : Submodule k (Vec k (n+1)))
    (b : Basis (Fin n) k U) : linearPullback (frameEmbedding b) (affineTranslate p F) ≠ 0 := by
  let ι := algebraMap k (Alg k)
  let G := affineTranslate p F
  let J := ((frameEmbedding b).toMatrix'.map ι).mulVecLin
  have inj : Function.Injective J := (frameEmbedding_baseChange b).1
  intro zero
  have van : linearPullback J (geometric G) = 0 :=
    (linearPullback_baseChange ι (frameEmbedding b) G).symm.trans (by rw [zero,map_zero])
  obtain ⟨L,one,prime,dvd,_⟩ := hyperplaneFactor J.range
    ((LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun _)) (geometric G)
    (by rintro _ ⟨x,rfl⟩; rw [← eval_linearPullback,van,map_zero])
  have geo : geometric G = affineTranslate (ι ∘ p) (geometric F) := affineTranslate_map ι p F
  have irreducible : Irreducible (geometric G) := geo ▸ affineTranslate_irreducible irr _
  have degree : (geometric G).totalDegree = F.totalDegree := by
    rw [geo,affineTranslate_degree]
    simp only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective]
  have le := totalDegree_le_of_dvd_of_isDomain
    (prime.irreducible.associated_of_dvd irreducible dvd).symm.dvd prime.ne_zero
  omega

/-- Projection from a smooth point embeds the rational zeros outside its
tangent hyperplane into the affine chart of directions with differential one. -/
private theorem quadric_offTangent_card [Fintype k] (F : Poly k (n+1))
    (deg : F.totalDegree ≤ 2) (p : Vec k (n+1)) (hp : eval p F = 0) :
    {x : Vec k (n+1) | eval x F = 0 ∧ quadricDifferential F p (x-p) ≠ 0}.ncard ≤
      Fintype.card k ^ n := by
  let l := quadricDifferential F p
  let t (x) := l (x-p)
  let w (x) := (t x)⁻¹ • (x-p)
  let S := {x | eval x F = 0 ∧ t x ≠ 0}
  let H := functionalPolynomial l - C 1
  let T := {v | eval v H = 0}
  have chart (x) (hx : x ∈ S) : l (w x) = 1 := by
    change l ((t x)⁻¹ • (x-p)) = 1
    rw [map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ hx.2
  have back (x) (hx : x ∈ S) : t x • w x = x-p := by
    simp only [w,smul_smul,mul_inv_cancel₀ hx.2,one_smul]
  have product (x) (hx : x ∈ S) : t x * eval (w x) (homogeneousComponent 2 F) = -1 := by
    have zero := quadric_lineValue F deg p (w x) hp (t x)
    rw [back x hx,sub_add_cancel,show eval x F = 0 from hx.1,
      show quadricDifferential F p (w x) = 1 from chart x hx,mul_one] at zero
    have factor : t x * (1+t x * eval (w x) (homogeneousComponent 2 F)) = 0 := by
      linear_combination -zero
    linear_combination (mul_eq_zero.mp factor).resolve_left hx.2
  have inj : S.InjOn w := by
    intro x hx y hy eq
    have px := product x hx
    rw [eq] at px
    have nz : eval (w y) (homogeneousComponent 2 F) ≠ 0 := by
      intro van
      simp [van] at px
    have scales := mul_right_cancel₀ nz (px.trans (product y hy).symm)
    exact sub_left_inj.mp (show x-p = y-p by rw [←back x hx,←back y hy,eq,scales])
  have maps : Set.MapsTo w S T := fun x hx ↦ by
    change eval (w x) (functionalPolynomial l - C 1) = 0
    rw [map_sub,eval_C,eval_functionalPolynomial,chart x hx,sub_self]
  have nz : H ≠ 0 := by
    intro zero
    have atZero := congrArg (eval (0 : Vec k (n+1))) zero
    simp only [H,map_sub,eval_functionalPolynomial,eval_C,map_zero,zero_sub,neg_eq_zero] at atZero
    exact one_ne_zero atZero
  have degree : H.totalDegree ≤ 1 :=
    (totalDegree_sub_C_le _ _).trans (functionalPolynomial_hom l).totalDegree_le
  exact (Set.ncard_le_ncard_of_injOn w maps inj).trans
    ((finiteFieldPolynomial_zeroCard H nz).trans ((Nat.mul_le_mul_right _ degree).trans_eq (one_mul _)))

/-- If every rational zero is singular, every line parallel to a direction
where the quadratic part is nonzero contains at most one such point. -/
private theorem quadric_allSingular_card [Fintype k] (F : Poly k (n+1)) (deg : F.totalDegree = 2)
    (sing : ∀ p, eval p F = 0 → quadricDifferential F p = 0) :
    {x : Vec k (n+1) | eval x F = 0}.ncard ≤ Fintype.card k ^ n := by
  classical
  let Q := homogeneousComponent 2 F
  have nonzero : Q ≠ 0 := by
    change homogeneousComponent 2 F ≠ 0
    rw [← deg]
    exact leadingPart_ne_zero (fun h ↦ by simp [h] at deg)
  have hom : Q.IsHomogeneous 2 := homogeneousComponent_mem ..
  obtain ⟨v,hv⟩ : ∃ v, eval v Q ≠ 0 := by
    by_contra! h
    apply nonzero (hom.eq_zero_of_forall_eval_eq_zero_of_le_card h ?_)
    rw [Cardinal.mk_fintype]
    exact_mod_cast (Fintype.one_lt_card (α := k))
  have nv : v ≠ 0 := by
    rintro rfl
    exact hv (by simpa using hom.eval_smul (0 : k) (0 : Vec k (n+1)))
  let W := k ∙ v
  let S := {x | eval x F = 0}
  have inj : S.InjOn W.mkQ := by
    intro x hx y hy eq
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.eq W).mp eq)
    have line := quadric_lineValue F deg.le y v hy s
    rw [hs,sub_add_cancel,show eval x F = 0 from hx,sing y hy,LinearMap.zero_apply,mul_zero,zero_add] at line
    have sz : s = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ((mul_eq_zero.mp line.symm).resolve_right hv)
    exact sub_eq_zero.mp (by rw [← hs,sz,zero_smul])
  have dim : finrank k (Vec k (n+1) ⧸ W) = n := by
    have d := W.finrank_quotient_add_finrank
    rw [show finrank k W = 1 from finrank_span_singleton nv,finrank_fin_fun] at d
    exact Nat.add_right_cancel d
  let _ := Fintype.ofFinite (Vec k (n+1) ⧸ W)
  have bound := Set.ncard_le_ncard_of_injOn W.mkQ (t := Set.univ) (fun _ _ ↦ Set.mem_univ _) inj
  simpa only [Set.ncard_univ,Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := k)
    (V := Vec k (n+1) ⧸ W),dim] using bound

/-- In affine dimension `n+1`, every geometrically irreducible quadric has
at most `q^(n+1) + 2*q^n` rational points, including in characteristic two. -/
theorem finiteFieldQuadric_pointCount [Fintype k] (F : Poly k ((n+1)+1)) (deg : F.totalDegree = 2)
    (irr : Irreducible (geometric F)) :
    {x : Vec k ((n+1)+1) | eval x F = 0}.ncard ≤
      Fintype.card k ^ (n+1) + 2 * Fintype.card k ^ n := by
  classical
  by_cases smooth : ∃ p, eval p F = 0 ∧ quadricDifferential F p ≠ 0
  · obtain ⟨p,hp,regular⟩ := smooth
    let l := quadricDifferential F p
    let U := l.ker
    have dim : finrank k U = n+1 := by
      have d := Module.Dual.finrank_ker_add_one_of_ne_zero regular
      rw [finrank_fin_fun] at d
      exact Nat.add_right_cancel d
    let b := finBasisOfFinrankEq k U dim
    let J := frameEmbedding b
    let H := linearPullback J (affineTranslate p F)
    let T := {z | eval z H = 0}
    let O := {x | eval x F = 0 ∧ l (x-p) ≠ 0}
    have nz : H ≠ 0 := finiteField_hyperplaneRestriction_ne_zero F (by omega) irr p U b
    have degree : H.totalDegree ≤ 2 := (linearPullback_totalDegree_le J _).trans
      ((translateDegree_le p F).trans deg.le)
    have tangent : T.ncard ≤ 2 * Fintype.card k ^ n :=
      (finiteFieldPolynomial_zeroCard H nz).trans (Nat.mul_le_mul_right _ degree)
    let shift (z) := J z+p
    have cover : {x | eval x F = 0} ⊆ O ∪ shift '' T := by
      intro x hx
      by_cases on : l (x-p) = 0
      · let u : U := ⟨x-p,on⟩
        have back : shift (b.equivFun u) = x := by
          change (b.equivFun.symm (b.equivFun u) : U).val + p = x
          rw [b.equivFun.symm_apply_apply]
          exact sub_add_cancel x p
        refine Or.inr ⟨b.equivFun u,?_,back⟩
        change eval (b.equivFun u) (linearPullback J (affineTranslate p F)) = 0
        rw [eval_linearPullback,affineTranslate_eval,show J (b.equivFun u)+p=x from back]
        exact hx
      · exact Or.inl ⟨hx,on⟩
    exact (Set.ncard_le_ncard cover).trans ((Set.ncard_union_le ..).trans
      (Nat.add_le_add (quadric_offTangent_card F deg.le p hp) ((Set.ncard_image_le).trans tangent)))
  · push Not at smooth
    exact (quadric_allSingular_card F deg smooth).trans (Nat.le_add_right ..)

/-- The degree-two branch of the affine point estimate in `PS`, with
constants uniform in the field, the dimension and the equation. -/
theorem finiteFieldQuadric_source (n : ℕ) (hn : 1 ≤ n) :
    ∃ C q₀ : ℝ, 0 ≤ C ∧ 1 ≤ q₀ ∧ ∀ (k : Type) [Field k] [Fintype k], q₀ ≤ Fintype.card k →
      ∀ F : Poly k (n+1), F.totalDegree = 2 → Irreducible (geometric F) →
        let q : ℝ := Fintype.card k
        CardBound {y : Vec k (n+1) | eval y F = 0} (q^n + C*q^((n:ℝ)-1/2)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine ⟨2,1,by norm_num,le_rfl,?_⟩
  intro k _ _ large F deg irr q
  refine ⟨Set.toFinite _,?_⟩
  have bound : ({x : Vec k ((d+1)+1) | eval x F = 0}.ncard : ℝ) ≤ q^(d+1) + 2*q^d := by
    dsimp only [q]
    exact_mod_cast finiteFieldQuadric_pointCount F deg irr
  have smaller : q^d ≤ q^((d.succ:ℝ)-1/2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le large (by push_cast; linarith)
  exact bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left smaller (by norm_num)))

end DimensionGrowth
