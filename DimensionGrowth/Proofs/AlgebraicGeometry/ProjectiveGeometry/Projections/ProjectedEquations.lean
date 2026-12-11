/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ChartProjection
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.CoordinateDimension
public import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.CoordinateGrid

/-! Applying elimination to a single polynomial family over the integers gives
bounds uniform in the coefficients, the algebraically closed field, and its
characteristic. Only the original coordinate projections are used. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped BigOperators

namespace DimensionGrowth

private abbrev CoeffRing (b n : ℕ) :=
  MvPolynomial ((Bool × Fin b) × (Fin n →₀ ℕ)) ℤ

private def exponents (b n : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (b+1)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding

private def universal (b n : ℕ) (j : Bool × Fin b) : MvPolynomial (Fin n) (CoeffRing b n) :=
  ∑ v ∈ exponents b n, monomial v (X (j,v))

private def specialize {k : Type} [Field k] {b n : ℕ}
    (F : Bool × Fin b → Poly k n) : CoeffRing b n →+* k :=
  eval₂Hom (Int.castRingHom k) (fun t ↦ (F t.1).coeff t.2)

private theorem specialize_universal {k : Type} [Field k] {b n : ℕ}
    (F : Bool × Fin b → Poly k n) (j : Bool × Fin b) (h : (F j).totalDegree ≤ b) :
    map (specialize F) (universal b n j) = F j := by
  classical
  have hsub : (F j).support ⊆ exponents b n := by
    intro v hv
    refine Finset.mem_map.mpr ⟨(v : Fin n → ℕ), Fintype.mem_piFinset.mpr (fun i ↦ ?_), ?_⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((monomial_le_degreeOf i hv).trans ((degreeOf_le_totalDegree _ _).trans h)))
    · exact Finsupp.equivFunOnFinite.symm_apply_apply v
  rw [universal, map_sum]
  simp only [map_monomial, specialize, eval₂Hom_X']
  exact (Finset.sum_subset hsub fun v _ hv ↦ by
    rw [notMem_support_iff.mp hv, map_zero]).symm.trans (support_sum_monomial_coeff _)

private def padded {α : Type*} (l : List α) (z : α) {b : ℕ} (i : Fin b) :=
  if h : i.val < l.length then l[i.val] else z

private theorem padded_forall {α : Type*} {l : List α} {b : ℕ} (hl : l.length ≤ b)
    (z : α) (P : α → Prop) (hz : P z) :
    (∀ i : Fin b, P (padded l z i)) ↔ ∀ t ∈ l, P t := by
  constructor
  · intro h v hv
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
    simpa [padded, i.isLt] using h ⟨i.val, lt_of_lt_of_le i.isLt hl⟩
  · intro h i
    unfold padded
    split
    · exact h _ (List.getElem_mem ..)
    · exact hz

private def specializedChart {R k : Type*} [CommRing R] [Field k] {m : ℕ}
    (φ : R →+* k) (U : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin m) R)) :
    Chart k m := ⟨List.ofFn (fun i ↦ map φ (U.g i)), [map φ U.f]⟩

private theorem parameterCharts_bound {R : Type*} [CommRing R] {m : ℕ}
    (T : PrimeSpectrum.ConstructibleSetData (MvPolynomial (Fin m) R)) :
    ∃ c : ℕ, ∀ (k : Type) [Field k] (φ : R →+* k),
      complexity {y : Vec k m | ∃ U ∈ T, (∀ i, eval₂ φ y (U.g i) = 0) ∧ eval₂ φ y U.f ≠ 0} c := by
  classical
  let size (U : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (Fin m) R)) :=
    U.n + 1 + U.f.totalDegree + Finset.univ.sup (fun i ↦ (U.g i).totalDegree)
  let c := m + T.card + T.sup size
  refine ⟨c, fun k _ φ ↦ ⟨by dsimp [c]; omega, T.toList.map (specializedChart φ), ?_, ?_, ?_⟩⟩
  · simp only [List.length_map, Finset.length_toList]
    dsimp [c]
    omega
  · intro V hV
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hV
    have hs : size U ≤ c := (Finset.le_sup (Finset.mem_toList.mp hU)).trans (Nat.le_add_left ..)
    have hdeg (p : MvPolynomial (Fin m) R) : (map φ p).totalDegree ≤ p.totalDegree :=
      Finset.sup_mono (support_map_subset φ p)
    refine ⟨?_, ?_⟩
    · simpa [specializedChart] using (show U.n+1 ≤ c by dsimp [size] at hs; omega)
    · intro P hP
      simp [specializedChart] at hP
      rcases hP with ⟨i, rfl⟩ | rfl
      · have hi := Finset.le_sup (f := fun i ↦ (U.g i).totalDegree) (Finset.mem_univ i)
        exact (hdeg _).trans (by dsimp [size] at hs; omega)
      · exact (hdeg _).trans (by dsimp [size] at hs; omega)
  · ext y
    simp [Chart.carrier, specializedChart, eval_map]

/-- The image of a single bounded chart under a prescribed selection of
coordinates has a chart presentation of uniformly bounded complexity. All
coefficients and all algebraically closed fields vary after the bound. -/
theorem uniform_coordinate_chart_projection (b n m : ℕ) (a : Fin m → Fin n) :
    ∃ c : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (U : Chart k n), U.bounded b →
      complexity ((fun x : Vec k n ↦ x ∘ a) '' U.carrier) c := by
  classical
  let R := CoeffRing b n
  let Y := MvPolynomial (Fin m) R
  let eqs (i : Fin (b+m)) : MvPolynomial (Fin n) Y := Fin.addCases
    (fun j ↦ map C (universal b n (false,j)))
    (fun j ↦ X (a j) - C (X j)) i
  let f : MvPolynomial (Fin n) Y := ∏ j : Fin b, map C (universal b n (true,j))
  obtain ⟨T, hT⟩ := chart_elimination_over_parameters f eqs
  obtain ⟨c, hc⟩ := parameterCharts_bound T
  refine ⟨c, ?_⟩
  intro k _ _ U hb
  let F : Bool × Fin b → Poly k n := fun (t,j) ↦
    if t then padded U.inequations 1 j else padded U.equations 0 j
  have heq := (padded_forall (Nat.le_of_add_right_le hb.1) (0 : Poly k n))
  have hne := (padded_forall (Nat.le_of_add_left_le hb.1) (1 : Poly k n))
  have hF (j : Bool × Fin b) : (F j).totalDegree ≤ b := by
    obtain ⟨t,j⟩ := j
    cases t
    · exact (heq (fun p ↦ p.totalDegree ≤ b) (by simp)).mpr
        (fun p hp ↦ hb.2 p (List.mem_append_left _ hp)) j
    · exact (hne (fun p ↦ p.totalDegree ≤ b) (by simp)).mpr
        (fun p hp ↦ hb.2 p (List.mem_append_right _ hp)) j
  let φ := specialize F
  have hspecial (y : Vec k m) (x : Vec k n) (j) :
      eval₂ (eval₂Hom φ y) x (map (C : R →+* Y) (universal b n j)) = eval x (F j) := by
    rw [eval₂_map, show (eval₂Hom φ y).comp C = φ from RingHom.ext fun _ ↦ eval₂Hom_C ..,
      eval₂_eq_eval_map, specialize_universal F j (hF j)]
  convert hc k φ using 1
  ext y
  change (∃ x ∈ U.carrier, x ∘ a = y) ↔ ∃ W ∈ T, _ ∧ _
  refine Iff.trans ?_ (hT k (eval₂Hom φ y))
  apply exists_congr
  intro x
  have hz (j : Fin b) : eval₂ (eval₂Hom φ y) x (eqs (Fin.castAdd m j)) = eval x (F (false,j)) := by
    simpa only [eqs, Fin.addCases_left] using hspecial y x (false,j)
  have hy (j : Fin m) : eval₂ (eval₂Hom φ y) x (eqs (Fin.natAdd b j)) = x (a j) - y j := by
    simp [eqs]
  have hopen : eval₂ (eval₂Hom φ y) x f ≠ 0 ↔ ∀ p ∈ U.inequations, eval x p ≠ 0 := by
    change eval₂Hom (eval₂Hom φ y) x (∏ _, _) ≠ 0 ↔ _
    rw [map_prod, Finset.prod_ne_zero_iff]
    simp only [Finset.mem_univ, forall_const, coe_eval₂Hom, hspecial]
    change (∀ j, eval x (padded U.inequations 1 j) ≠ 0) ↔ _
    exact hne (fun p ↦ eval x p ≠ 0) (by simp)
  rw [hopen, Fin.forall_fin_add]
  simp_rw [hz, hy, sub_eq_zero]
  rw [show (∀ j, eval x (F (false,j)) = 0) ↔ ∀ p ∈ U.equations, eval x p = 0 from
    by simpa [F] using heq (fun p ↦ eval x p = 0) (map_zero _)]
  change (((∀ p ∈ U.equations, eval x p = 0) ∧ _) ∧ x ∘ a = y) ↔ _
  rw [funext_iff]
  exact and_right_comm

/-- One degree bound for relations on every selection of `m` coordinates
of a bounded-complexity set of dimension less than `m` over any algebraically
closed field. -/
theorem uniform_coordinate_relations (b n m : ℕ) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (S : Set (Vec k n)) (e : ℕ),
      complexity S b → dimAtMost S e → e < m → coordinateRelations S m D := by
  classical
  choose c hc using uniform_coordinate_chart_projection b n m
  let M := Finset.univ.sup c
  refine ⟨b*(M*M), ?_⟩
  intro k _ _ S e hS he hem a
  obtain ⟨F, hF0, hF⟩ := coordinate_equation_of_dimension S he hem a
  obtain ⟨_, parts, hlen, hb, hs⟩ := hS
  have chart (j : Fin parts.length) :
      ∃ P : Poly k m, P ≠ 0 ∧ P.totalDegree ≤ c a * c a ∧
        ∀ x ∈ (parts.get j).carrier, eval (x ∘ a) P = 0 := by
    let U := parts.get j
    have hU : U ∈ parts := parts.get_mem j
    let Y := (fun x : Vec k n ↦ x ∘ a) '' U.carrier
    have hv : F ∈ vanishingIdeal k Y := by
      rintro _ ⟨x, hx, rfl⟩
      exact hF x (hs ▸ ⟨U, hU, hx⟩)
    obtain ⟨P, hp, hd, hz⟩ := bounded_equation_of_equation Y (hc a k U (hb U hU)) F hF0 hv
    exact ⟨P, hp, hd, fun x hx ↦ hz _ ⟨x, hx, rfl⟩⟩
  choose P hp hd hz using chart
  refine ⟨∏ j, P j, Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hp j), ?_, ?_⟩
  · have ha : c a ≤ M := Finset.le_sup (Finset.mem_univ a)
    calc
      _ ≤ ∑ j, (P j).totalDegree := totalDegree_finsetProd ..
      _ ≤ ∑ _j : Fin parts.length, c a * c a := Finset.sum_le_sum fun j _ ↦ hd j
      _ ≤ b*(M*M) := by simpa using Nat.mul_le_mul hlen (Nat.mul_le_mul ha ha)
  · intro x hx
    obtain ⟨U, hU, hxu⟩ := hs ▸ hx
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hU
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hz j x hxu)

/-- The geometric grid assertion of BOX in every codimension. -/
theorem constructibleGrid_bound (b n : ℕ) :
    ∃ C : ℝ, ∀ (k : Type) [Field k] [IsAlgClosed k] (S : Set (Vec k n))
      (G : Fin n → Finset k) (e L : ℕ), 1 ≤ L → complexity S b → dimAtMost S e →
      (∀ i, (G i).card ≤ L) → CardBound (S ∩ gridSet G) (C*L^e) := by
  classical
  choose D hD using uniform_coordinate_relations b n
  let M := (Finset.range n).sup (fun e ↦ D (e+1))
  refine ⟨(((M+1)^n : ℕ) : ℝ), ?_⟩
  intro k _ _ S G e L hL hb he hG
  let T := (Fintype.piFinset G).filter (· ∈ S)
  have hT : S ∩ gridSet G = (T : Set (Vec k n)) := by ext x; simp [T, gridSet, and_comm]
  rw [hT]
  refine ⟨T.finite_toSet, ?_⟩
  rw [Set.ncard_coe_finset]
  suffices T.card ≤ (M+1)^n * L^e by exact_mod_cast this
  by_cases hen : e < n
  · have hrel := hD (e+1) k S e hb he (Nat.lt_succ_self e)
    apply card_le_of_coordinateRelations T G hL hG
      (fun x hx ↦ Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1)
    intro a
    obtain ⟨P, hp, hd, hz⟩ := hrel a
    exact ⟨P, hp, hd.trans (Finset.le_sup (f := fun j ↦ D (j+1)) (Finset.mem_range.mpr hen)),
      fun x hx ↦ hz x (Finset.mem_filter.mp hx).2⟩
  · calc
      T.card ≤ (Fintype.piFinset G).card := Finset.card_filter_le ..
      _ = ∏ i, (G i).card := Fintype.card_piFinset _
      _ ≤ ∏ _i : Fin n, L := Finset.prod_le_prod (fun i _ ↦ hG i)
      _ = L^n := by simp
      _ ≤ L^e := Nat.pow_le_pow_right hL (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

end DimensionGrowth
