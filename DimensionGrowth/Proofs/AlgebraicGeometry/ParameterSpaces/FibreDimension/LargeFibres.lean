/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertDimension
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.MvPolynomial.Degrees

/-! The dimension of the parameter locus with large fibres. For each
selection of base and fibre coordinates choose an equation on their joint
projection. On a dense fibre projection the equation vanishes identically
in the fibre coordinates. Specializing those coordinates at a fixed point
then gives an equation on the base, with the original degree bound. -/

public noncomputable section
open MvPolynomial
open scoped BigOperators

namespace DimensionGrowth

variable {k : Type} [Field k]

/-- Relations on every choice of d+1 original coordinates bound the
dimension of the closure, including for reducible and nonclosed sets. -/
theorem dimAtMost_of_coordinate_equations {n d : ℕ} (S : Set (Vec k n))
    (h : ∀ a : Fin (d+1) → Fin n, ∃ P : Poly k (d+1), P ≠ 0 ∧
      ∀ x ∈ S, eval (x ∘ a) P = 0) : dimAtMost S d := by
  apply dimAtMost_of_affineDim_le
  apply quotientDimension_of_components
  intro I hI
  let : I.IsPrime := hI.isPrime
  obtain ⟨r, a, hd, hi⟩ := independent_projective_coordinates I
  rw [hd]
  suffices r ≤ d by exact_mod_cast this
  by_contra! hr
  let j := Fin.castLEEmb (show d + 1 ≤ r by omega)
  obtain ⟨P, hn, hv⟩ := h (a ∘ j)
  let q := Ideal.Quotient.mkₐ k I
  have zero : rename (a ∘ j) P ∈ vanishingIdeal k S := fun x hx ↦ by
    simpa only [MvPolynomial.aeval_eq_eval, eval_rename] using hv x hx
  have eq : q.comp (rename (a ∘ j)) = aeval ((fun i ↦ q (X (a i))) ∘ j) := by
    ext i; simp [Function.comp_def]
  apply hn
  apply algebraicIndependent_iff.mp (hi.comp j j.injective)
  rw [← eq]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI.le zero)

/-- A set of dimension greater than d has a dense projection on d+1
original coordinates, even if its closure has several components. -/
theorem exists_dense_coordinate_projection {m d : ℕ} (S : Set (Vec k m)) (hS : ¬ dimAtMost S d) :
    ∃ a : Fin (d+1) → Fin m, ∀ P : Poly k (d+1), (∀ x ∈ S, eval (x ∘ a) P = 0) → P = 0 := by
  by_contra! h
  apply hS (dimAtMost_of_coordinate_equations S (fun a ↦ ?_))
  obtain ⟨P, hv, hn⟩ := h a
  exact ⟨P, hn, hv⟩

/-- Parameters whose fibre in the last n coordinates has dimension
strictly greater than s. Empty fibres are excluded for every s. -/
@[expose] def largeFibreLocus {m n : ℕ} (Z : Set (Vec k (m+n))) (s : ℕ) : Set (Vec k m) :=
  {y | ¬ dimAtMost {x | Fin.append y x ∈ Z} s}

private theorem eval_append_subst {p q r : ℕ} (F : Fin p → Poly k r) (G : Fin q → Poly k r)
    (z : Vec k r) (P : Poly k (p+q)) :
    eval z (aeval (Fin.append F G) P) =
      eval (Fin.append (fun i ↦ eval z (F i)) (fun j ↦ eval z (G j))) P := by
  change aeval (R := k) z (aeval (Fin.append F G) P) = _
  rw [comp_aeval_apply, MvPolynomial.aeval_eq_eval]
  congr 2
  funext i
  cases i using Fin.addCases <;> simp [MvPolynomial.aeval_eq_eval]

private theorem fibreProjection_equation [Infinite k] {p q : ℕ} (P : Poly k (p+q))
    (hp : P ≠ 0) : ∃ Q : Poly k p, Q ≠ 0 ∧ Q.totalDegree ≤ P.totalDegree ∧
      ∀ y : Vec k p, (∀ t : Vec k q, eval (Fin.append y t) P = 0) → eval y Q = 0 := by
  obtain ⟨z, hz⟩ : ∃ z : Vec k (p+q), eval z P ≠ 0 := by
    by_contra! h; exact hp (MvPolynomial.funext fun z ↦ (h z).trans (map_zero _).symm)
  let u := fun j ↦ z (Fin.natAdd p j)
  let Q := aeval (Fin.append X (C ∘ u)) P
  have ev (y : Vec k p) : eval y Q = eval (Fin.append y u) P := by
    simp only [Q, eval_append_subst, eval_X, Function.comp_apply, eval_C]
  refine ⟨Q, ?_, ?_, fun y h ↦ (ev y).trans (h u)⟩
  · intro h
    apply hz
    have hz' := ev (fun i ↦ z (Fin.castAdd q i))
    rw [h, map_zero, show Fin.append (fun i ↦ z (Fin.castAdd q i)) u = z from
      Fin.append_castAdd_natAdd] at hz'
    exact hz'.symm
  · apply (totalDegree_aeval_le (D := 1) P ?_).trans_eq (mul_one _)
    intro i _
    cases i using Fin.addCases <;> simp

private theorem largeFibre_relations [Infinite k] {m n s t D : ℕ} (Z : Set (Vec k (m+n)))
    (rel : coordinateRelations Z ((t+1)+(s+1)) D) :
    coordinateRelations (largeFibreLocus Z s) (t+1) (Fintype.card (Fin (s+1) → Fin n) * D) := by
  classical
  intro a
  let I := Fin (s+1) → Fin n
  let coords (b : I) := Fin.append (Fin.castAdd n ∘ a) (Fin.natAdd m ∘ b)
  choose P hn hd hv using fun b : I ↦ rel (coords b)
  choose Q hQ deg van using fun b : I ↦ fibreProjection_equation (P b) (hn b)
  refine ⟨∏ b, Q b, Finset.prod_ne_zero_iff.mpr (fun b _ ↦ hQ b), ?_, ?_⟩
  · exact (totalDegree_finsetProd ..).trans ((Finset.sum_le_sum (fun b _ ↦ (deg b).trans (hd b))).trans_eq
      (by simp [I]))
  · intro y hy
    let S := {x : Vec k n | Fin.append y x ∈ Z}
    change ¬ dimAtMost S s at hy
    obtain ⟨b, dense⟩ := exists_dense_coordinate_projection S hy
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    apply van
    let R := aeval (Fin.append (C ∘ (y ∘ a)) X) (P b)
    have ev (w : Vec k (s+1)) : eval w R = eval (Fin.append (y ∘ a) w) (P b) := by
      simp only [R, eval_append_subst, eval_C, eval_X, Function.comp_def]
    have zero : R = 0 := by
      apply dense
      intro x hx
      rw [ev]
      have eq : Fin.append y x ∘ coords b = Fin.append (y ∘ a) (x ∘ b) := by
        funext i
        cases i using Fin.addCases <;> simp [coords, Function.comp_def, -Fin.natAdd_eq_addNat]
      rw [← eq]
      exact hv b (Fin.append y x) hx
    intro w
    rw [← ev, zero, map_zero]

/-- For a bounded incidence of dimension at most t+s+1, the parameters
with fibre of dimension at least s+1 are contained in a bounded closed
set of dimension at most t. The presentation budget is uniform in the
incidence and in the algebraically closed field. -/
theorem largeFibreCover (m n b t s : ℕ) :
    ∃ C, ∀ (k : Type) [Field k] [IsAlgClosed k] (Z : Set (Vec k (m+n))),
      complexity Z b → dimAtMost Z ((t+(s+1) : ℕ) : ℤ) →
      ∃ Y : Set (Vec k m), complexity Y C ∧ dimAtMost Y t ∧ largeFibreLocus Z s ⊆ Y := by
  classical
  let A := Fin (t+1) → Fin m
  let I := Fin (s+1) → Fin n
  obtain ⟨D, relations⟩ := uniform_coordinate_relations b (m+n) ((t+1)+(s+1))
  let C := m + Fintype.card A + Fintype.card I * D + 1
  refine ⟨C, ?_⟩
  intro k _ _ Z hb hd
  have rel := largeFibre_relations Z (t := t) (s := s) (relations k Z (t+(s+1)) hb hd (by omega))
  choose P hn deg van using rel
  let Y := {y : Vec k m | ∀ a : A, eval (y ∘ a) (P a) = 0}
  let e := (Fintype.equivFin A).symm
  let eqn (i : Fin (Fintype.card A)) := rename (e i) (P (e i))
  let U : Chart k m := ⟨List.ofFn eqn, []⟩
  refine ⟨Y, ⟨by dsimp [C]; omega, [U], by simp [C], ?_, ?_⟩,
    dimAtMost_of_coordinate_equations Y (fun a ↦ ⟨P a, hn a, fun _ hy ↦ hy a⟩),
    fun y hy a ↦ van a y hy⟩
  · intro W hW
    obtain rfl := List.mem_singleton.mp hW
    refine ⟨by simp [U, C]; omega, ?_⟩
    intro g hg
    obtain ⟨i, rfl⟩ : ∃ i, eqn i = g := by simpa [U] using hg
    exact (totalDegree_rename_le ..).trans ((deg (e i)).trans (by dsimp [C, I]; omega))
  · ext y
    simp only [Y, U, Chart.carrier, eqn, Set.mem_ofPred_eq, List.mem_singleton, exists_eq_left,
      List.forall_mem_ofFn_iff, List.not_mem_nil, false_implies, implies_true, and_true, eval_rename]
    exact e.surjective.forall

private theorem dense_projection_product [Infinite k] {n d : ℕ} (S : Set (Vec k n)) (a : Fin d → Fin n)
    (dense : ∀ P : Poly k d, (∀ x ∈ S, eval (x ∘ a) P = 0) → P = 0)
    (R : Poly k (d+d)) (h : ∀ x ∈ S, ∀ y ∈ S, eval (Fin.append (x ∘ a) (y ∘ a)) R = 0) : R = 0 := by
  have left (x : Vec k n) (hx : x ∈ S) (v : Vec k d) : eval (Fin.append (x ∘ a) v) R = 0 := by
    let P := aeval (Fin.append (C ∘ (x ∘ a)) X) R
    have ev (v : Vec k d) : eval v P = eval (Fin.append (x ∘ a) v) R := by
      simp only [P, eval_append_subst, Function.comp_def, eval_C, eval_X]
    rw [← ev, dense P (fun y hy ↦ (ev _).trans (h x hx y hy)), map_zero]
  apply MvPolynomial.funext
  intro z
  let v := fun i ↦ z (Fin.natAdd d i)
  let P := aeval (Fin.append X (C ∘ v)) R
  have ev (u : Vec k d) : eval u P = eval (Fin.append u v) R := by
    simp only [P, eval_append_subst, Function.comp_def, eval_X, eval_C]
  have hp := dense P (fun x hx ↦ (ev _).trans (left x hx v))
  have hz := ev (fun i ↦ z (Fin.castAdd d i))
  rw [hp, map_zero, show Fin.append (fun i ↦ z (Fin.castAdd d i)) v = z from Fin.append_castAdd_natAdd] at hz
  exact hz.symm.trans (map_zero _).symm

/-- The open set of ordered vector pairs whose selected two-coordinate
minor is nonzero. The open condition implies independence of the rows. -/
@[expose] def independentPairSet {n : ℕ} (S : Set (Vec k n)) (a : Fin 2 → Fin n) :
    Set (Vec k (n+n)) := {z | let x := z ∘ Fin.castAdd n; let y := z ∘ Fin.natAdd n;
      x ∈ S ∧ y ∈ S ∧ x (a 0) * y (a 1) - x (a 1) * y (a 0) ≠ 0}

/-- An affine cone containing a projective curve supplies at least four
dimensions of ordered independent vectors. Only the affine dimension
hypothesis is needed. The same pair of coordinate columns works on
a four-dimensional part of the product. -/
theorem independentPairs_large_dimension [Infinite k] {n : ℕ} (S : Set (Vec k n))
    (hS : ¬ dimAtMost S 1) : ∃ a : Fin 2 → Fin n, ¬ dimAtMost (independentPairSet S a) 3 := by
  obtain ⟨a, dense⟩ := exists_dense_coordinate_projection (d := 1) S hS
  refine ⟨a, fun hd ↦ ?_⟩
  let b : Fin (2+2) → Fin (n+n) := Fin.append (Fin.castAdd n ∘ a) (Fin.natAdd n ∘ a)
  obtain ⟨P, hp, hv⟩ := coordinate_equation_of_dimension _ (e := 3) hd (by decide : 3 < 2+2) b
  let Δ : Poly k (2+2) := X ((0 : Fin 2).castAdd 2) * X ((1 : Fin 2).natAdd 2) -
    X ((1 : Fin 2).castAdd 2) * X ((0 : Fin 2).natAdd 2)
  have det (u v : Vec k 2) : eval (Fin.append u v) Δ = u 0 * v 1 - u 1 * v 0 := by
    simp only [Δ, map_sub, map_mul, eval_X, Fin.append_left, Fin.append_right]
  have hn : Δ ≠ 0 := by
    intro he
    have hz := det ![1,0] ![0,1]
    simp [he] at hz
  apply (mul_ne_zero hp hn) (dense_projection_product S a dense (P*Δ) ?_)
  intro x hx y hy
  rw [map_mul, det]
  by_cases h : x (a 0) * y (a 1) - x (a 1) * y (a 0) = 0
  · simp [Function.comp_def, h]
  have inPair : Fin.append x y ∈ independentPairSet S a := by
    simpa only [independentPairSet, Set.mem_ofPred_eq, Function.comp_def,
      Fin.append_left, Fin.append_right] using And.intro hx (And.intro hy h)
  have eq : Fin.append x y ∘ b = Fin.append (x ∘ a) (y ∘ a) := by
    funext i
    cases i using Fin.addCases <;> simp [b, Function.comp_def, -Fin.natAdd_eq_addNat]
  rw [← eq, hv _ inPair, zero_mul]

end DimensionGrowth
