/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverEvaluation
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneCurveDeterminant
import Mathlib.Algebra.Ring.GeomSum

/-! Homogeneous Taylor columns in any smooth projective residue class.
Every power is measured on the same original integral evaluations. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped BigOperators Classical
namespace DimensionGrowth

theorem projectiveResidue_inverseModPow {R k : Type*} [CommRing R] [Field k]
    (red : R →+* k) (surj : Function.Surjective red) (a : R) (nz : red a ≠ 0) (q : ℕ) :
    ∃ w : R, 1-w*a ∈ (RingHom.ker red)^q := by
  obtain ⟨b,hb⟩ := surj (red a)⁻¹
  let v := 1-b*a
  have small : v ∈ RingHom.ker red := by simp [v,RingHom.mem_ker,hb,nz]
  let z := ∑ j ∈ Finset.range q, v^j
  have eq := geom_sum_mul_neg v q
  change z*(1-v) = 1-v^q at eq
  refine ⟨z*b,?_⟩
  convert Ideal.pow_mem_pow small q using 1
  dsimp only [v] at eq ⊢
  linear_combination -eq

/-- At any positive or zero precision, the Taylor basis on an occupied
smooth projective residue class can be taken over the original ring.
Its generators are indexed by monomials in n local parameters. -/
theorem smoothProjectiveClass_jets {R k : Type*} [CommRing R] [Field k]
    {n m δ : ℕ} (red : R →+* k) (surj : Function.Surjective red)
    (F : Poly R (n+2)) (hom : F.IsHomogeneous δ) (x : Fin m → Vec R (n+2))
    (on : ∀ i, eval (x i) F = 0) (b : Vec k (n+2)) (nb : b ≠ 0)
    (repr : ∀ i, ∃ s : k, s ≠ 0 ∧ red ∘ x i = s • b)
    (smooth : ∃ j, eval b (pderiv j (MvPolynomial.map red F)) ≠ 0) (o : Fin m) (t q : ℕ) :
    ∃ V : (Fin n →₀ ℕ) → Fin m → R, ∀ G : Poly R (n+2), G.IsHomogeneous t →
      ∃ c : (Fin n →₀ ℕ) → R, ∀ i, eval (x i) G -
        ∑ d ∈ jetExponents n q, c d*V d i ∈ (RingHom.ker red)^q := by
  obtain ⟨u,g,z,slice,uu,ctx,scaled⟩ := smoothProjectiveClass_jetChart red F hom x on b nb repr smooth o
  obtain ⟨M,expand⟩ := smoothJetGenerators surj ctx o 0 q
  choose w inv using fun i ↦ projectiveResidue_inverseModPow red surj (u i^t)
    (by rw [map_pow]; exact pow_ne_zero t (uu i)) q
  refine ⟨fun d i ↦ w i*M d i,?_⟩
  intro G hG
  obtain ⟨c,hc⟩ := expand (slice G)
  refine ⟨c,fun i ↦ ?_⟩
  have rel : u i^t*eval (x i) G-∑ d ∈ jetExponents n q, c d*M d i ∈ (RingHom.ker red)^q := by
    simpa only [pow_zero,one_mul,Nat.mul_zero,Nat.zero_add,scaled G hG] using hc i
  have mem := ((RingHom.ker red)^q).add_mem
    (((RingHom.ker red)^q).mul_mem_left (w i) rel)
    (((RingHom.ker red)^q).mul_mem_right (eval (x i) G) (inv i))
  have sum : (∑ d ∈ jetExponents n q, c d*(w i*M d i)) =
      w i*∑ d ∈ jetExponents n q, c d*M d i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  rw [sum]
  convert mem using 1
  ring

/-- One chart monomial regarded as a homogeneous polynomial in all
the original coordinates, over any commutative ring. -/
def projectiveChartMonomial (R : Type) [CommRing R] {n t : ℕ} (d : AffineTerms n t) :
    Poly R (n+1) := X (0:Fin (n+1))^(t-d.val.degree)*rename Fin.succ (monomial d.val 1)

theorem projectiveChartMonomial_homogeneous (R : Type) [CommRing R] {n t : ℕ} (d : AffineTerms n t) :
    (projectiveChartMonomial R d).IsHomogeneous t := by
  have h := (isHomogeneous_X_pow (R := R) (0 : Fin (n+1)) (t-d.val.degree)).mul
    (IsHomogeneous.rename_isHomogeneous (f := Fin.succ) (isHomogeneous_monomial (1:R) (show d.val.degree=d.val.degree from rfl)))
  rwa [Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_jetExponents.mp d.property))] at h

theorem projectiveChartMonomial_eval {R : Type} [CommRing R] {n t : ℕ} (x : Vec R (n+1))
    (d : AffineTerms n t) : eval x (projectiveChartMonomial R d) = projectiveChartEntry x d := by
  simp only [projectiveChartMonomial,map_mul,map_pow,eval_X,eval_rename,projectiveChartEntry]
  rfl

private theorem classJets_on_subset {R k : Type} [CommRing R] [Field k]
    {n m δ : ℕ} (red : R →+* k) (surj : Function.Surjective red)
    (F : Poly R (n+2)) (hom : F.IsHomogeneous δ) (x : Fin m → Vec R (n+2))
    (on : ∀ i, eval (x i) F = 0) (b : Point k (n+2)) (I : Finset (Fin m))
    (repr : ∀ i ∈ I, ∃ s : k, s ≠ 0 ∧ red ∘ x i = s • b.rep)
    (smooth : ∃ j, eval b.rep (pderiv j (MvPolynomial.map red F)) ≠ 0) (t q : ℕ) :
    ∃ V : (Fin n →₀ ℕ) → Fin m → R, ∀ G : Poly R (n+2), G.IsHomogeneous t →
      ∃ c : (Fin n →₀ ℕ) → R, ∀ i ∈ I, eval (x i) G -
        ∑ d ∈ jetExponents n q, c d*V d i ∈ (RingHom.ker red)^q := by
  by_cases present : I.Nonempty
  · obtain ⟨o,ho⟩ := present
    let z i := if i ∈ I then x i else x o
    obtain ⟨V,gen⟩ := smoothProjectiveClass_jets red surj F hom z (fun i ↦ by
      dsimp only [z]; split <;> apply on) b.rep b.rep_ne_zero (fun i ↦ by
      dsimp only [z]; split <;> first | exact repr i (by assumption) | exact repr o ho) smooth o t q
    refine ⟨V,fun G hp ↦ ?_⟩
    obtain ⟨c,hc⟩ := gen G hp
    exact ⟨c,fun i hi ↦ by simpa only [z,ite_eq_left hi] using hc i⟩
  · exact ⟨0,fun _ _ ↦ ⟨0,fun i hi ↦ (present ⟨i,hi⟩).elim⟩⟩

/-- Assemble independent presentations on disjoint row classes. The sum
of their ranks controls the same original columns at the given precision. -/
theorem columnApproximation_partition {R κ : Type} [CommRing R] [Fintype κ]
    {m q : ℕ} (P : Ideal R) (M : Matrix (Fin m) (Fin m) R)
    (label : Fin m → κ) (r : κ → ℕ)
    (parts : ∀ b, ∃ (U : Matrix (Fin m) (Fin (r b)) R) (W : Matrix (Fin (r b)) (Fin m) R),
      ∀ i, label i = b → ∀ j, M i j - (U*W) i j ∈ P^q) :
    columnApproximation P M q (∑ b, r b) := by
  choose U W approx using parts
  let B := (b : κ) × Fin (r b)
  let e : B ≃ Fin (∑ b, r b) := Fintype.equivFinOfCardEq (by simp [B])
  let left (i : Fin m) (b : B) := if label i = b.1 then U b.1 i b.2 else 0
  let right (b : B) (j : Fin m) := W b.1 b.2 j
  refine ⟨of (fun i a ↦ left i (e.symm a)),of (fun a j ↦ right (e.symm a) j),fun i j ↦ ?_⟩
  rw [Matrix.mul_apply]
  have sum : (∑ a, left i (e.symm a)*right (e.symm a) j) = (U (label i)*W (label i)) i j := by
    rw [e.symm.sum_comp (fun b : B ↦ left i b*right b j),Fintype.sum_sigma]
    simp [left,right,ite_mul,Matrix.mul_apply]
  simpa only [of_apply,sum] using approx (label i) i rfl j

/-- Homogeneous columns at the original projective rows in arbitrary
hypersurface dimension. Each ignored row costs one generator and each
occupied smooth projective class costs one n-variable Taylor basis. -/
theorem projectiveSmoothResidues_columns {R k : Type} [CommRing R] [Field k] {n m t δ : ℕ}
    (red : R →+* k) (surj : Function.Surjective red) (F : Poly R (n+2)) (hom : F.IsHomogeneous δ)
    (x : Fin m → Vec R (n+2)) (on : ∀ i, eval (x i) F = 0)
    (S : Finset (Point k (n+2))) (u : Finset (Fin m))
    (classes : ∀ i ∉ u, ∃ b : S, ∃ s : k, s ≠ 0 ∧ red ∘ x i = s • b.val.rep)
    (smooth : ∀ b : S, ∃ j, eval b.val.rep (pderiv j (MvPolynomial.map red F)) ≠ 0)
    (G : Fin m → Poly R (n+2)) (deg : ∀ j, (G j).IsHomogeneous t) (q : ℕ) :
    columnApproximation (RingHom.ker red) (of fun i j ↦ eval (x i) (G j)) q
      (u.card+S.card*(jetExponents n q).card) := by
  choose mark scale ns repr using classes
  let label (i : Fin m) : u ⊕ S := if h : i ∈ u then .inl ⟨i,h⟩ else .inr (mark i h)
  let T := jetExponents n q
  let r : u ⊕ S → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ T.card)
  have card : (∑ b, r b) = u.card+S.card*T.card := by simp [r,Fintype.sum_sum_type]
  rw [← card]
  apply columnApproximation_partition _ _ label r
  intro key
  rcases key with b | b
  · refine ⟨of (fun _ _ ↦ 1),of (fun _ j ↦ eval (x b.val) (G j)),?_⟩
    intro i same j
    have hi : i ∈ u := by by_contra h; simp [label,h] at same
    have eq : i = b.val := congrArg Subtype.val (Sum.inl.inj (show Sum.inl (β := S) ⟨i,hi⟩ = .inl b by
      simpa only [label,dite_eq_left hi] using same))
    change eval (x i) (G j) - (∑ _ : Fin 1, (1:R)*eval (x b.val) (G j)) ∈ _
    simp [eq]
  · let I := Finset.univ.filter (fun i ↦ label i = Sum.inr b)
    have matching (i) (hi : i ∈ I) : ∃ a : k, a ≠ 0 ∧ red ∘ x i = a • b.val.rep := by
      have same := (Finset.mem_filter.mp hi).2
      have good : i ∉ u := by intro h; simp [label,h] at same
      have eq : mark i good = b := Sum.inr.inj (by simpa only [label,dite_eq_right good] using same)
      exact ⟨scale i good,ns i good,eq ▸ repr i good⟩
    obtain ⟨V,expand⟩ := classJets_on_subset red surj F hom x on b.val I matching (smooth b) t q
    choose c approx using fun j ↦ expand (G j) (deg j)
    let e : T ≃ Fin T.card := Fintype.equivFinOfCardEq (by simp)
    refine ⟨of (fun i a ↦ V (e.symm a).val i),of (fun a j ↦ c j (e.symm a).val),?_⟩
    intro i same j
    have sum : (∑ a : Fin T.card, V (e.symm a).val i * c j (e.symm a).val) =
        ∑ d ∈ T, c j d * V d i := by
      simp only [mul_comm (V _ i)]
      exact (e.symm.sum_comp (fun d : T ↦ c j d.val*V d.val i)).trans (Finset.sum_coe_sort T (fun d ↦ c j d * V d i))
    change eval (x i) (G j) - (∑ a : Fin T.card, V (e.symm a).val i*c j (e.symm a).val) ∈ _
    rw [sum]
    exact approx j i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩)

/-- All maximal minors of the original projective matrix are divisible
at the same prime by the explicit sum of precision deficits. -/
theorem projectiveSmoothResidues_minorIdeal {R k : Type} [CommRing R] [IsDedekindDomain R]
    [Field k] {n m δ : ℕ} (red : R →+* k) (surj : Function.Surjective red) (nonzero : RingHom.ker red ≠ ⊥)
    (F : Poly R (n+2)) (hom : F.IsHomogeneous δ) (x : Fin m → Vec R (n+2)) (on : ∀ i, eval (x i) F = 0)
    (S : Finset (Point k (n+2))) (u : Finset (Fin m))
    (classes : ∀ i ∉ u, ∃ b : S, ∃ s : k, s ≠ 0 ∧ red ∘ x i = s • b.val.rep)
    (smooth : ∀ b : S, ∃ j, eval b.val.rep (pderiv j (MvPolynomial.map red F)) ≠ 0)
    (t J : ℕ) : rowMinorIdeal (projectiveChartEvaluation x t) ≤
      (RingHom.ker red)^(∑ j ∈ Finset.range J, (m-(u.card+S.card*(j+n).choose n))) := by
  let : (RingHom.ker red).IsPrime := RingHom.ker_isPrime red
  apply Ideal.span_le.mpr
  rintro _ ⟨c,rfl⟩
  let G (j : Fin m) := projectiveChartMonomial R (c j)
  have eq : (projectiveChartEvaluation x t).submatrix id c = of (fun i j ↦ eval (x i) (G j)) :=
    Matrix.ext fun i j ↦ (projectiveChartMonomial_eval (x i) (c j)).symm
  have localBound := originalDet_mem_of_precision (RingHom.ker red) nonzero (of (fun i j ↦ eval (x i) (G j)))
    (fun q ↦ u.card+S.card*(jetExponents n q).card) J (fun j _ ↦ projectiveSmoothResidues_columns
      red surj F hom x on S u classes smooth G (fun z ↦ projectiveChartMonomial_homogeneous R (c z)) (j+1))
  have count (j : ℕ) : (jetExponents n (j+1)).card = (j+n).choose n := by
    simpa only [AffineTerms,Fintype.card_coe] using card_affineTerms n j
  rw [rowMinor,eq]
  simp only [count,Fintype.card_fin] at localBound
  exact localBound

end DimensionGrowth
