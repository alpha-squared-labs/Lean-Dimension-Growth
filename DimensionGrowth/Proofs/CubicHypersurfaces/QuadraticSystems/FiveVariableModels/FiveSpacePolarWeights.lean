/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicMixedPolar
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import Mathlib.Logic.Equiv.Fintype

/-! Nonzero polar entries on the geometric five-space of the quadric-span count in effective rank eight.
The two three-element index sets of a nonzero minor may differ. Each
omits just one of the four weights on the covector kernel. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth

/-- A geometric column uses only original coordinates of at least its assigned weight. -/
def supportedAtWeight {k : Type} [Field k] {n : ℕ} (w : Vec ℝ n) (a : ℝ) (x : Vec k n) : Prop :=
  ∀ i, x i ≠ 0 → a ≤ w i

/-- A nonzero mixed polar detects a monomial of the original cubic. Hence
geometric weighted column operations preserve the cubic weight inequality. -/
theorem cubicMixedPolar_weight {k : Type} [Field k] {n : ℕ} {G : Poly k n} {w : Vec ℝ n}
    (weights : normalWeights G w) {x y z : Vec k n} {a b c : ℝ}
    (hx : supportedAtWeight w a x) (hy : supportedAtWeight w b y) (hz : supportedAtWeight w c z)
    (nonzero : cubicMixedPolar G x y z ≠ 0) : a+b+c ≤ 1 := by
  classical
  have expansion : cubicMixedPolar G x y z =
      ∑ l, z l * ∑ j, y j * ∑ i, x i * (pderiv l (pderiv j (pderiv i G))).coeff 0 := by
    simp [cubicMixedPolar,polar,smul_eq_C_mul,Finset.mul_sum,eval_zero,constantCoeff_eq]
  rw [expansion] at nonzero
  obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hl)
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hj)
  have derivative := right_ne_zero_of_mul hi
  simp only [coeff_pderiv,zero_add] at derivative
  have original := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul derivative))
  have bound := weights.2 _ (mem_support_iff.mpr original)
  have single (s : Fin n) : (∑ h, ((Finsupp.single s 1 : Fin n →₀ ℕ) h:ℝ)*w h) = w s := by
    simp [Finsupp.single_apply]
  simp only [Finsupp.add_apply,Nat.cast_add,add_mul,Finset.sum_add_distrib,single] at bound
  linarith only [hx i (left_ne_zero_of_mul hi),hy j (left_ne_zero_of_mul hj),hz l (left_ne_zero_of_mul hl),bound]

/-- Choose an order-three minor in the original basis of the four-space. -/
private theorem fiveSpace_rankMinor {k : Type} [Field k] (M : Mat k 4) (rank : 3 ≤ M.rank) :
    ∃ p q : Fin 3 ↪ Fin 4, (M.submatrix p q).det ≠ 0 := by
  classical
  obtain ⟨κ,c,hc,span,ind⟩ := exists_linearIndependent' k M.col
  let : Finite κ := Finite.of_injective c hc
  let : Fintype κ := Fintype.ofFinite κ
  have card : Fintype.card κ = M.rank := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp ind,Set.finrank,span,finrank_span_range_col]
  let e := (Fin.castLEEmb (card ▸ rank)).trans (Fintype.equivFin κ).symm.toEmbedding
  let q := e.trans ⟨c,hc⟩
  obtain ⟨p,minor⟩ := exists_row_minor (M.submatrix id q) (ind.comp e e.injective)
  exact ⟨p,q,minor⟩

/-- The first column is transverse to H, the next two represent H/S, the
fourth detects the covector on S, and the last four span its kernel in S.
The test only needs their mixed polar values in the original coordinates. -/
def fiveSpacePolarMinor {k : Type} [Field k] (G : Poly k 8) (w : Vec ℝ 8) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 8)) (x : Fin 8 → Vec k 8) (v : Vec k 8),
    (∀ i, supportedAtWeight w (w (σ i)) (x i)) ∧ supportedAtWeight w (w (σ 2)) v ∧
    cubicMixedPolar G (x 1) v (x 3) ≠ 0 ∧
      3 ≤ (Matrix.of (fun i j : Fin 4 ↦ cubicMixedPolar G (x 0)
        (x (Fin.natAdd 4 i)) (x (Fin.natAdd 4 j)))).rank

/-- An order-three minor costs the transverse weight three times. Each
of its two deleted basis columns costs at most `M`. -/
theorem fiveSpacePolar_rankWeight {k : Type} [Field k] {n : ℕ} {G : Poly k n} {w : Vec ℝ n}
    (weights : normalWeights G w) (x : Vec k n) (y : Fin 4 → Vec k n) (d : Vec ℝ 4)
    (u M : ℝ) (hx : supportedAtWeight w u x) (hy : ∀ i, supportedAtWeight w (d i) (y i))
    (cap : ∀ i,d i ≤ M) (rank : 3 ≤ (Matrix.of (fun i j ↦ cubicMixedPolar G x (y i) (y j))).rank) :
    3*u+2*((∑ i,d i)-M) ≤ 3 := by
  classical
  obtain ⟨p,q,nonzero⟩ := fiveSpace_rankMinor _ rank
  rw [det_apply] at nonzero
  obtain ⟨τ,_,term⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
  have product : (∏ i : Fin 3, cubicMixedPolar G x (y (p (τ i))) (y (q i))) ≠ 0 := by
    intro zero
    exact term (by simp only [Matrix.submatrix_apply,Matrix.of_apply,zero,smul_zero])
  have part (i : Fin 3) : u+d (p (τ i))+d (q i) ≤ 1 :=
    cubicMixedPolar_weight weights hx (hy _) (hy _)
      (Finset.prod_ne_zero_iff.mp product i (Finset.mem_univ _))
  have sum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ part i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Equiv.sum_comp τ (fun i ↦ d (p i))] at sum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  norm_num only [Nat.cast_ofNat,mul_one] at sum
  have drop (f : Fin 3 ↪ Fin 4) : (∑ i,d i) ≤ (∑ j,d (f j))+M := by
    obtain ⟨e,h⟩ := Equiv.Perm.exists_extending_pair (Fin.castSucc : Fin 3 → Fin 4) f
      (Fin.castSucc_injective 3) f.injective
    calc
      _ = ∑ i,d (e i) := (Equiv.sum_comp e d).symm
      _ = (∑ j,d (f j))+d (e (Fin.last 3)) := by rw [Fin.sum_univ_castSucc]; simp only [h]
      _ ≤ _ := add_le_add le_rfl (cap _)
  linarith only [sum,drop p,drop q]

/-- A minor of order three suffices at both ranks three and four. Its
row and column omissions each cost at most the maximum original weight. -/
theorem fiveSpacePolarMinor_weight {k : Type} [Field k] {G : Poly k 8} {w : Vec ℝ 8}
    (weights : normalWeights G w) (test : fiveSpacePolarMinor G w) :
    (∑ i,w i) - Finset.univ.sup' Finset.univ_nonempty w ≤ 5/2 := by
  classical
  obtain ⟨σ,x,v,supported,hv,hit,rank⟩ := test
  let u := w ∘ σ
  let d (i : Fin 4) := u (Fin.natAdd 4 i)
  let M := Finset.univ.sup' Finset.univ_nonempty w
  have base := cubicMixedPolar_weight weights (supported 1) hv (supported 3) hit
  change u 1+u 2+u 3 ≤ 1 at base
  have sum := fiveSpacePolar_rankWeight weights (x 0) (fun i ↦ x (Fin.natAdd 4 i)) d (u 0) M
    (supported 0) (fun i ↦ supported _) (fun i ↦ Finset.le_sup' w (Finset.mem_univ _)) rank
  have count : (∑ i,w i) = (u 0+u 1+u 2+u 3)+(∑ i,d i) := by
    rw [← Equiv.sum_comp σ w,Fin.sum_univ_add (a := 4) (b := 4),Fin.sum_univ_four]
    rfl
  change (∑ i,w i)-M ≤ 5/2
  have nonneg : 0 ≤ u 0 := (weights.1 _).1
  linarith only [sum,count,base,nonneg]

/-- The weight test may be witnessed only over the algebraic closure,
while the quotient frame, short-vertex condition and point count are on K. -/
theorem fiveSpacePolarMinor_count (rect : Claim.eightWeightAlternatives)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) (hn : 10 ≤ n) (hA : 1 ≤ A) :
    withEpsilon K n (fun F B ↦ effective F = 8 ∧ ¬singularCodim F 1 ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (A*B) ∧ ∃ (G : Poly K 8) (w : Vec ℝ 8),
        quotientFrame F A G w ∧ fiveSpacePolarMinor (geometric G) w) := by
  apply (rect K n A hn hA).monoFamily
  rintro F B _ ⟨rank,normal,low,free,G,w,frame,test⟩
  have original := frame.choose_spec.2.2.1
  have weights : normalWeights (geometric G) w := by
    refine ⟨original.1,fun a ha ↦ original.2 a ?_⟩
    simpa only [geometric,support_map_of_injective _ (algebraMap K (Alg K)).injective] using ha
  have budget := fiveSpacePolarMinor_weight weights test
  refine ⟨rank,normal,low,free,G,w,frame,?_⟩
  by_cases high : 1/2 < Finset.univ.sup' Finset.univ_nonempty w
  · exact Or.inl ⟨high,budget⟩
  · exact Or.inr ⟨le_of_not_gt high,by linarith [le_of_not_gt high]⟩

end DimensionGrowth
