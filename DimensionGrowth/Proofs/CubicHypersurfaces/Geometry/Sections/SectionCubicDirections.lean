/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.Polynomials.PowerSubstitution
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameHeight
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles

/-! A single integral shear for the first column in the short-section counts for cubic fivefolds
and sixfolds. Its direction has first coordinate one, and it nearly attains the largest
coefficient at every infinite place. The finite list precedes the choice of cubic. -/

public noncomputable section
open MvPolynomial NumberField Module
namespace DimensionGrowth

theorem sectionCubic_archimedeanDirection (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ (U : Finset (Vec ℤ (n+1))) (C : ℝ), 1 ≤ C ∧ (∀ u ∈ U, u 0 = 1) ∧
      ∀ F : Poly K (n+1), F.IsHomogeneous 3 → ∃ u ∈ U,
        ∀ (v : InfinitePlace K) (e : Fin (n+1) →₀ ℕ),
          v (F.coeff e) ≤ C * v (eval (fun i ↦ (u i : K)) F) := by
  classical
  let d := 3 * 4^(n+1)
  let M := Fintype.card (InfinitePlace K) * d + 1
  let T : Finset ℤ := (Finset.range M).map Nat.castEmbedding
  let dir (t : ℤ) (i : Fin (n+1)) := t^(4^i.val-1)
  obtain ⟨c, hc, large⟩ := integerNodes_archimedean K T d
  have oneM : (1:ℝ) ≤ M := by exact_mod_cast (Nat.le_add_left 1 _)
  refine ⟨T.image dir, c*(M:ℝ)^3, one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ oneM), ?_, ?_⟩
  · intro u hu
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
    simp [dir]
  intro F hom
  let g := powerSubstitution 4 F
  have deg : g.natDegree ≤ d := (powerSubstitution_degree (by decide : 1 ≤ 4) F).trans
    (Nat.mul_le_mul_right _ hom.totalDegree_le)
  obtain ⟨S, sub, size, good⟩ := large 1 (fun _ ↦ g) (fun _ ↦ deg)
  have card : T.card = M := by simp [T]
  have many : 0 < S.card := by rw [card] at size; dsimp only [M] at size; omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp many
  refine ⟨dir t, Finset.mem_image_of_mem dir (sub ht), ?_⟩
  let u (i : Fin (n+1)) : K := dir t i
  have scaled : (fun i : Fin (n+1) ↦ (t:K) ^ 4^i.val) = (t:K) • u := by
    funext i
    have exp : 4^i.val - 1 + 1 = 4^i.val := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
    simp only [Pi.smul_apply, smul_eq_mul, u, dir, Int.cast_pow, ← pow_succ', exp]
  have evaluates : g.eval (t:K) = (t:K)^3 * eval u F := by
    rw [show g = powerSubstitution 4 F from rfl, powerSubstitution_eval, scaled, hom.eval_smul]
  have bounded (v : InfinitePlace K) : v (t:K) ≤ M := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp (sub ht)
    simp only [Nat.castEmbedding_apply, Int.cast_natCast, v.map_natCast]
    exact_mod_cast (Finset.mem_range.mp hj).le
  intro v e
  by_cases he : e ∈ F.support
  · have idx := (powerIndex_le_of_mem_support (by decide : 1 ≤ 4) F he).trans
      (Nat.mul_le_mul_right _ hom.totalDegree_le)
    let j : Fin 1 × Fin (d+1) := (0, ⟨powerIndex 4 e, Nat.lt_succ_of_le idx⟩)
    have coeff : v (F.coeff e) ≤ polynomialCoeffMax v (fun _ : Fin 1 ↦ g) d := by
      rw [← powerSubstitution_coeff F (hom.totalDegree_le.trans_lt (by decide : 3 < 4)) he]
      exact Finite.le_ciSup (fun l : Fin 1 × Fin (d+1) ↦ v (g.coeff l.2)) j
    have hit : v (F.coeff e) ≤ c * v (g.eval (t:K)) := by
      simpa only [polynomialValueMax, ciSup_const] using coeff.trans (good t ht v)
    rw [evaluates, map_mul, map_pow, ← mul_assoc] at hit
    exact hit.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (apply_nonneg ..) (bounded v) 3) (zero_le_one.trans hc)) (apply_nonneg ..))
  · rw [notMem_support_iff.mp he, map_zero]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans hc) (by positivity)) (apply_nonneg ..)

/-- After balancing the equation, the same direction has norm at least
a fixed multiple of the original projective coefficient height. This
retains the integral content over a number field of arbitrary class number. -/
theorem sectionCubic_balancedDirection (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ (U : Finset (Vec ℤ (n+1))) (C : ℝ), 1 ≤ C ∧ (∀ u ∈ U, u 0 = 1) ∧
      ∀ (F : Poly K (n+1)), F.IsHomogeneous 3 → F ≠ 0 →
        ∃ (s : Kˣ) (u : Vec ℤ (n+1)), u ∈ U ∧
          largeCoefficients ((s:K) • F) (C * coeffHeight F) ∧
          coeffHeight F ≤ C * (|Algebra.norm ℚ (eval (fun i ↦ (u i:K)) ((s:K) • F))| : ℝ) := by
  classical
  obtain ⟨U, c, hc, head, direction⟩ := sectionCubic_archimedeanDirection K n
  obtain ⟨a, ha, balance⟩ := cubicFrame_balanceCoefficients K
  let C := max a (c^finrank ℚ K)
  refine ⟨U, C, ha.trans (le_max_left ..), head, ?_⟩
  intro F hom nz
  obtain ⟨s, size⟩ := balance _ F
  let P := (s:K) • F
  have hp : P.IsHomogeneous 3 := by simpa only [P, smul_eq_C_mul] using hom.C_mul (s:K)
  obtain ⟨u, hu, large⟩ := direction P hp
  let z := eval (fun i ↦ (u i:K)) P
  have supp : P.support = F.support := MvPolynomial.support_smul_eq s.ne_zero F
  let x (e : F.support) : 𝓞 K := ⟨P.coeff e.val, (size e.val (supp.symm ▸ e.property)).1⟩
  obtain ⟨e, he⟩ := support_nonempty.mpr nz
  have ne : x ⟨e,he⟩ ≠ 0 := fun h ↦ mem_support_iff.mp (supp.symm ▸ he)
    (congrArg (fun b : 𝓞 K ↦ (b:K)) h)
  have nx : x ≠ 0 := fun h ↦ ne (congrFun h _)
  let : Nonempty F.support := ⟨⟨e,he⟩⟩
  let I := Ideal.span (Set.range x)
  have normI : (1:ℝ) ≤ I.absNorm := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (fun bot ↦ ne (by
      have mem : x ⟨e,he⟩ ∈ I := Ideal.subset_span (Set.mem_range_self _)
      simpa only [bot, Submodule.mem_bot] using mem)))
  have height : Height.mulHeight (fun j ↦ (x j:K)) = coeffHeight F := by
    change Height.mulHeight ((s:K) • (fun j : F.support ↦ F.coeff j.val)) = _
    exact Height.mulHeight_smul_eq_mulHeight _ s.ne_zero
  have localNonneg (v : InfinitePlace K) : 0 ≤ ⨆ j, v (x j:K) :=
    Real.iSup_nonneg fun j ↦ apply_nonneg v (x j:K)
  have localBound (v : InfinitePlace K) : (⨆ j, v (x j:K)) ≤ c * v z :=
    ciSup_le fun j ↦ large v j.val
  refine ⟨s, u, hu, fun m hm ↦ ⟨(size m hm).1, fun v ↦ ((size m hm).2 v).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (Height.mulHeight_pos _).le)⟩, ?_⟩
  calc
    coeffHeight F ≤ Height.mulHeight (fun j ↦ (x j:K)) * I.absNorm := by
      rw [height]; exact le_mul_of_one_le_right (Height.mulHeight_pos _).le normI
    _ = ∏ v : InfinitePlace K, (⨆ j, v (x j : K))^v.mult := integralTupleHeight x nx
    _ ≤ ∏ v : InfinitePlace K, (c * v z)^v.mult := Finset.prod_le_prod₀
      (fun v _ ↦ pow_nonneg (localNonneg v) _)
      (fun v _ ↦ pow_le_pow_left₀ (localNonneg v) (localBound v) _)
    _ = c^(finrank ℚ K) * (|Algebra.norm ℚ z| : ℝ) := by
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        InfinitePlace.sum_mult_eq, InfinitePlace.prod_eq_abs_norm, Rat.cast_abs]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

/-- Every parallel line has the same coefficient of degree three. The
construction over the coefficient ring applies also to integral models. -/
theorem sectionCubic_parallelLine {R : Type*} [CommRing R] {n : ℕ} {F : Poly R n}
    (hom : F.IsHomogeneous 3) (u b : Vec R n) :
    ∃ g : Polynomial R, g.natDegree ≤ 3 ∧ g.coeff 3 = eval u F ∧
      ∀ t : R, g.eval t = eval (t • u + b) F := by
  let col (i : Fin n) : Poly R 2 := C (u i) * X 0 + C (b i) * X 1
  let Q := aeval col F
  have lin (i) : (col i).IsHomogeneous 1 :=
    ((isHomogeneous_X R (0 : Fin 2)).C_mul (u i)).add ((isHomogeneous_X R (1 : Fin 2)).C_mul (b i))
  have deg : Q.IsHomogeneous 3 := by simpa only [one_mul, mul_one] using hom.aeval col lin
  obtain ⟨g, upper, model, _⟩ := binaryForm_univariate Q deg
  have val (y : Vec R 2) : eval y Q = eval (fun i ↦ u i * y 0 + b i * y 1) F := by
    change aeval (R := R) y (aeval col F) = _
    rw [comp_aeval_apply]
    simp only [col, map_add, map_mul, aeval_X, aeval_C,
      Algebra.algebraMap_self_apply, MvPolynomial.aeval_eq_eval]
  refine ⟨g, upper, ?_, fun t ↦ ?_⟩
  · have atInf := val (Pi.single 0 1)
    rw [← model] at atInf
    simpa [Polynomial.homogenize, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, Pi.single_apply] using atInf
  · have affine := g.aeval_homogenize_of_eq_one upper (![t,1] : Vec R 2) (by simp)
    change eval ![t,1] (g.homogenize 3) = g.eval t at affine
    rw [← affine, model, val]
    apply congrArg (fun y : Vec R n ↦ eval y F)
    funext i
    simp [Pi.smul_apply, mul_comm]

end DimensionGrowth
