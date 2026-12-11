/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverFromChart
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldQuadricCount
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-! Projection from an affine rational point of multiplicity at least one
less than the degree. The two top homogeneous parts govern every line
through the point, in arbitrary characteristic. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n m : ℕ}

/-- The multiplicity hypothesis on the original point ideal eliminates
all but the two top homogeneous components after translation. -/
theorem finiteFieldPointOrder_topComponents {F : Poly k n} {p : Vec k n}
    (degree : F.totalDegree = m+1) (high : pointOrderAtLeast F p m) :
    let P := affineTranslate p F
    P = homogeneousComponent m P + homogeneousComponent (m+1) P := by
  intro P
  have low := (mem_pow_idealOfVars_iff' m P).mp high
  have vanish : ∑ i ∈ Finset.range m, homogeneousComponent i P = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply homogeneousComponent_eq_zero'
    intro a ha eq
    exact mem_support_iff.mp ha (low a (eq ▸ Finset.mem_range.mp hi))
  have sum := sum_homogeneousComponent P
  rw [show P.totalDegree = m+1 from (affineTranslate_degree p F).trans degree,
    Finset.sum_range_succ,Finset.sum_range_succ,vanish,zero_add] at sum
  exact sum.symm

/-- If the two homogeneous components have consecutive degrees, at most
one zero of their sum off the lower component lies in each rational direction. -/
private theorem pointOrder_openCard [Fintype k] {Q G : Poly k (n+1)}
    (hm : 0 < m) (quad : Q.IsHomogeneous m) (top : G.IsHomogeneous (m+1)) :
    {z : Vec k (n+1) | eval z (Q+G) = 0 ∧ eval z Q ≠ 0}.ncard ≤
      Fintype.card k^n + n*Fintype.card k^(n-1) := by
  classical
  let q := Fintype.card k
  let S := {z : Vec k (n+1) | eval z (Q+G) = 0 ∧ eval z Q ≠ 0}
  have atZero : eval (0 : Vec k (n+1)) Q = 0 := by simpa [hm.ne'] using quad.eval_smul (0:k) 0
  have nonzero (x : S) : x.val ≠ 0 := fun z ↦ x.property.2 (z ▸ atZero)
  let dir (x : S) := Projectivization.mk k x.val (nonzero x)
  have inj : Function.Injective dir := by
    intro x y eq
    obtain ⟨a,scale⟩ := (Projectivization.mk_eq_mk_iff k ..).mp eq
    change (a:k) • y.val = x.val at scale
    have hx : eval x.val Q + eval x.val G = 0 := (map_add ..).symm.trans x.property.1
    have hy : eval y.val Q + eval y.val G = 0 := (map_add ..).symm.trans y.property.1
    have ng : eval y.val G ≠ 0 := by
      intro z
      rw [z,add_zero] at hy
      exact y.property.2 hy
    rw [←scale,quad.eval_smul,top.eval_smul,pow_succ] at hx
    have factor : (a:k)^m * (((a:k)-1)*eval y.val G) = 0 := by
      linear_combination hx - (a:k)^m * hy
    have one : (a:k) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp
      ((mul_eq_zero.mp factor).resolve_left (pow_ne_zero _ a.ne_zero))).resolve_right ng)
    exact Subtype.ext (scale.symm.trans (by rw [one,one_smul]))
  have card := Nat.card_le_card_of_injective dir inj
  rw [Nat.card_coe_set_eq,Projectivization.card_of_finrank k _ (finrank_fin_fun k),
    Finset.sum_range_succ,Nat.card_eq_fintype_card] at card
  have tail : ∑ i ∈ Finset.range n,q^i ≤ n*q^(n-1) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range n,q^(n-1) := Finset.sum_le_sum fun i hi ↦
        Nat.pow_le_pow_right Fintype.card_pos (by have := Finset.mem_range.mp hi; omega)
      _ = _ := by simp
  exact card.trans ((Nat.add_le_add_right tail _).trans_eq (Nat.add_comm ..))

/-- With a rational point of multiplicity exactly one less than the
degree, the error is O(q^(n-1)) in affine dimension n. -/
theorem finiteFieldTwoTopParts_count (n m : ℕ) (hm : 0 < m) :
    ∃ C ≥ (0:ℝ), ∀ (k : Type) [Field k] [Fintype k] (Q G : Poly k (n+1)),
      Q.IsHomogeneous m → G.IsHomogeneous (m+1) → Q ≠ 0 → (Q+G).totalDegree = m+1 →
      Irreducible (geometric (Q+G)) →
      CardBound {x : Vec k (n+1) | eval x (Q+G) = 0} (residueSize k^n+C*residueSize k^(n-1)) := by
  obtain ⟨c,cp,boundary⟩ := finiteFieldProperIntersection_count n (m+1)
  refine ⟨(n:ℝ)+c,add_nonneg (Nat.cast_nonneg _) cp,?_⟩
  intro k _ _ Q G hQ hG nz deg irr
  let U := {x : Vec k (n+1) | eval x (Q+G) = 0 ∧ eval x Q ≠ 0}
  let E := {x : Vec k (n+1) | eval x (Q+G) = 0 ∧ eval x Q = 0}
  have cover : {x : Vec k (n+1) | eval x (Q+G) = 0} ⊆ U ∪ E := by
    intro x hx
    by_cases h : eval x Q = 0
    · exact Or.inr ⟨hx,h⟩
    · exact Or.inl ⟨hx,h⟩
  have openCount : (U.ncard:ℝ) ≤ residueSize k^n+n*residueSize k^(n-1) := by
    unfold residueSize
    exact_mod_cast pointOrder_openCard hm hQ hG
  have proper := boundary k (Q+G) Q irr deg.le nz (by rw [hQ.totalDegree nz,deg]; omega)
  have bound := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le U E)
  refine ⟨Set.toFinite _,(Nat.cast_le.mpr bound).trans ?_⟩
  rw [Nat.cast_add]
  exact (add_le_add openCount proper.2).trans_eq (by ring)

private theorem pointOrder_translateIrreducible {F : Poly k n} (irr : Irreducible (geometric F))
    (p : Vec k n) : Irreducible (geometric (affineTranslate p F)) := by
  change Irreducible (map _ (affineTranslate p F))
  rw [affineTranslate_map]
  exact affineTranslate_irreducible irr _

private theorem pointOrder_countTranslate [Fintype k] {F : Poly k n} (p : Vec k n) {b : ℝ}
    (centered : CardBound {x | eval x (affineTranslate p F) = 0} b) :
    CardBound {x | eval x F = 0} b := by
  refine ⟨Set.toFinite _,(Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn (fun x ↦ x-p) ?_ ?_ centered.1)).trans centered.2⟩
  · intro x hx
    change eval (x-p) (affineTranslate p F) = 0
    rwa [affineTranslate_eval,sub_add_cancel]
  · exact sub_left_injective.injOn

/-- An exact multiplicity δ-1 point gives the stronger error on the original
affine equation, independently of any estimate in a lower dimension. -/
theorem finiteFieldPointOrder_exact_count (n m : ℕ) (hm : 0 < m) :
    ∃ C ≥ (0:ℝ), ∀ (k : Type) [Field k] [Fintype k] (F : Poly k (n+1)) (p : Vec k (n+1)),
      F.totalDegree = m+1 → Irreducible (geometric F) → pointOrderAtLeast F p m →
      ¬pointOrderAtLeast F p (m+1) →
      CardBound {x | eval x F = 0} (residueSize k^n+C*residueSize k^(n-1)) := by
  obtain ⟨C,cp,strong⟩ := finiteFieldTwoTopParts_count n m hm
  refine ⟨C,cp,?_⟩
  intro k _ _ F p deg irr high exactOrder
  let P := affineTranslate p F
  let Q := homogeneousComponent m P
  let G := homogeneousComponent (m+1) P
  have parts : P = Q+G := finiteFieldPointOrder_topComponents deg high
  have nz : Q ≠ 0 := by
    intro z
    apply exactOrder
    apply (mem_pow_idealOfVars_iff' (m+1) P).mpr
    intro a low
    rw [parts,z,zero_add,show G = homogeneousComponent (m+1) P from rfl,coeff_homogeneousComponent]
    simp [low.ne]
  have ir := pointOrder_translateIrreducible irr p
  have pd : P.totalDegree = m+1 := (affineTranslate_degree p F).trans deg
  apply pointOrder_countTranslate p
  change CardBound {x | eval x P = 0} _
  rw [parts]
  exact strong k Q G (homogeneousComponent_mem ..) (homogeneousComponent_mem ..) nz
    (parts ▸ pd) (parts ▸ ir)

/-- In case the lower of the two components vanishes, the translate is
already a cone. Its chart has dimension one less. In particular this
controls every cubic with an affine rational singular point. -/
theorem finiteFieldPointOrder_count (n δ : ℕ) (degree : 2 ≤ δ)
    (previous : finiteFieldHypersurfaceCountAt n δ) :
    ∃ C q₀ : ℝ, 0 ≤ C ∧ 1 ≤ q₀ ∧ ∀ (k : Type) [Field k] [Fintype k], q₀ ≤ Fintype.card k →
      ∀ (F : Poly k ((n+1)+1)), F.totalDegree = δ → Irreducible (geometric F) →
        (∃ p, pointOrderAtLeast F p (δ-1)) → let q := residueSize k
        CardBound {x : Vec k ((n+1)+1) | eval x F = 0} (q^(n+1)+C*q^(((n+1:ℕ):ℝ)-1/2)) := by
  let m := δ-1
  have succ : m+1 = δ := by dsimp only [m]; omega
  obtain ⟨c,cp,strong⟩ := finiteFieldTwoTopParts_count (n+1) m (by dsimp only [m]; omega)
  obtain ⟨d,q₀,dp,one,cone⟩ := finiteFieldConeCount_of_chart n δ degree previous
  refine ⟨max c d,q₀,cp.trans (le_max_left ..),one,?_⟩
  rintro k _ _ large F deg irr ⟨p,hp⟩ q
  let P := affineTranslate p F
  let Q := homogeneousComponent m P
  let G := homogeneousComponent (m+1) P
  have parts : P = Q+G := finiteFieldPointOrder_topComponents (deg.trans succ.symm) hp
  have pd : P.totalDegree = δ := (affineTranslate_degree p F).trans deg
  have pi : Irreducible (geometric P) := pointOrder_translateIrreducible irr p
  have smaller : q^n ≤ q^(((n+1:ℕ):ℝ)-1/2) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (one.trans large)
    push_cast
    linarith
  have ge : 0 ≤ q^(((n+1:ℕ):ℝ)-1/2) := Real.rpow_nonneg (zero_le_one.trans (one.trans large)) _
  have centered : CardBound {x : Vec k ((n+1)+1) | eval x P = 0} (q^(n+1)+max c d*q^(((n+1:ℕ):ℝ)-1/2)) := by
    by_cases zero : Q = 0
    · have hom : P.IsHomogeneous δ := by
        rw [parts,zero,zero_add,←succ]
        exact homogeneousComponent_mem ..
      exact (cone k large P ⟨hom,pi⟩).weaken (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right ..) ge))
    · have h := strong k Q G (homogeneousComponent_mem ..) (homogeneousComponent_mem ..) zero
          (parts ▸ pd.trans succ.symm) (parts ▸ pi)
      rw [←parts] at h
      simpa only [Nat.add_sub_cancel] using h.weaken (add_le_add le_rfl
        ((mul_le_mul_of_nonneg_left (by simpa only [Nat.add_sub_cancel] using smaller) cp).trans
          (mul_le_mul_of_nonneg_right (le_max_left ..) ge)))
  exact pointOrder_countTranslate p centered

/-- The remaining hypersurfaces have neither a rational direction of degree
one nor a rational point of multiplicity at least δ-1. -/
@[expose] def finiteFieldCountWithoutCentre (n δ : ℕ) : Prop :=
  ∃ C q₀ : ℝ, 0 ≤ C ∧ 1 ≤ q₀ ∧ ∀ (k : Type) [Field k] [Fintype k], q₀ ≤ Fintype.card k →
    ∀ F : Poly k (n+1), F.totalDegree = δ → Irreducible (geometric F) → ¬hasLinearDirection F →
    (∀ p, ¬pointOrderAtLeast F p (δ-1)) → let q := residueSize k
    CardBound {y : Vec k (n+1) | eval y F = 0} (q^n + C*q^((n:ℝ)-1/2))

/-- Combine the two projection arguments with a point estimate for the
remaining equations. The constants and field thresholds precede all choices
of the ground field, equation, direction and point. -/
theorem finiteFieldCountAt_of_projectionCases (n δ : ℕ) (degree : 2 ≤ δ)
    (previous : finiteFieldHypersurfaceCountAt n δ) (rest : finiteFieldCountWithoutCentre (n+1) δ) :
    finiteFieldHypersurfaceCountAt (n+1) δ := by
  apply finiteFieldCountAt_of_withoutLinear (n+1) δ (by omega)
  obtain ⟨c,u,cp,uone,high⟩ := finiteFieldPointOrder_count n δ degree previous
  obtain ⟨d,v,dp,vone,other⟩ := rest
  refine ⟨max c d,max u v,cp.trans (le_max_left ..),uone.trans (le_max_left ..),?_⟩
  intro k _ _ large F deg irr nonlinear q
  have power : 0 ≤ q^(((n+1:ℕ):ℝ)-1/2) := Real.rpow_nonneg (by unfold q residueSize; positivity) _
  by_cases point : ∃ p, pointOrderAtLeast F p (δ-1)
  · exact (high k ((le_max_left ..).trans large) F deg irr point).weaken (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_left ..) power))
  · exact (other k ((le_max_right ..).trans large) F deg irr nonlinear (not_exists.mp point)).weaken
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right ..) power))

/-- There is no geometrically irreducible univariate equation of degree at
least two. This supplies the dimension-zero start of the cone reduction. -/
theorem finiteFieldZeroDimensional_count (δ : ℕ) (degree : 2 ≤ δ) :
    finiteFieldHypersurfaceCountAt 0 δ := by
  refine ⟨0,1,le_rfl,le_rfl,?_⟩
  intro k _ _ _ F deg irr
  let e := uniqueAlgEquiv (Alg k) (Fin 1)
  let P := e (geometric F)
  have ip : Irreducible P := (MulEquiv.irreducible_iff e.toMulEquiv).mpr irr
  have pd : P.natDegree = 1 := (IsAlgClosed.splits P).natDegree_eq_one_of_irreducible ip
  have constant (a : Alg k) : e.symm (Polynomial.C a) = C a := by
    simp [e,uniqueAlgEquiv_symm_apply]
  have variable' : e.symm Polynomial.X = X default := by simp [e,uniqueAlgEquiv_symm_apply]
  have shape : geometric F = C (P.coeff 1)*X default + C (P.coeff 0) := by
    calc
      _ = e.symm P := (e.symm_apply_apply _).symm
      _ = _ := by
        conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one pd.le]
        rw [map_add,map_mul,constant,constant,variable']
  have low : (geometric F).totalDegree ≤ 1 := by
    rw [shape]
    exact (totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (by simp)) (by simp))
  have orig : F.totalDegree ≤ 1 := by
    simpa only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using low
  omega

/-- After the unconditional quadrics, the plane-cubic trace inequality
and the remaining affine hypersurfaces suffice in all dimensions. For
cubics in the latter class the rational affine singular locus is empty. -/
theorem finiteFieldHypersurfaceCount_of_projectionCases (hasse : weierstrassTraceBound)
    (rest : ∀ n δ : ℕ, 1 ≤ n → 3 ≤ δ → ¬(n=1 ∧ δ=3) → finiteFieldCountWithoutCentre n δ) :
    Claim.finiteFieldHypersurfaceCount := by
  intro n δ dim degree
  rcases eq_or_lt_of_le degree with rfl | higher
  · exact finiteFieldQuadric_source n dim
  have all : ∀ r : ℕ, finiteFieldHypersurfaceCountAt r δ := by
    intro r
    induction r with
    | zero => exact finiteFieldZeroDimensional_count δ (by omega)
    | succ r ih =>
      by_cases plane : r+1=1 ∧ δ=3
      · obtain ⟨rd,rfl⟩ := plane
        obtain rfl : r=0 := by omega
        change finiteFieldHypersurfaceCountAt 1 3
        simpa only [finiteFieldHypersurfaceCountAt,Nat.cast_one] using
          finiteFieldPlaneCubic_source_of_projectivelySmooth (finiteField_planeCubic_of_Weierstrass hasse)
      · exact finiteFieldCountAt_of_projectionCases r δ (by omega) ih (rest (r+1) δ (by omega) higher plane)
  exact all n

end DimensionGrowth
