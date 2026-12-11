/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.AffineChartGridHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.WeightedCubicValues
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.TranslatedConeMinima
import Mathlib.Algebra.MvPolynomial.Funext

/-! Height of the seven-variable cubic attached to a translated cone.
On the chart t=1 its values are evaluations of the original integral
equation at points of house O(B^(1/[K:Q])). -/

public noncomputable section
open MvPolynomial Module NumberField
namespace DimensionGrowth

theorem translatedCone_coefficientHeight (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1:ℝ), ∀ (g : Poly (𝓞 K) 3) (G : Poly K 3) (v : Vec K 3) (l : ℕ) (B : ℝ),
      g.totalDegree = 3 → G.IsHomogeneous 3 → G ≠ 0 → 1 ≤ B → (l:ℝ) ≤ 2*B^((finrank ℚ K:ℝ)⁻¹) →
      (∀ x, eval x (MvPolynomial.map (algebraMap (𝓞 K) K) g) = eval (x-v) G) →
        coeffHeight (linearPullback (translatedConeInput (l:K) v) G) ≤ C*B^3*weightedCoefficientHeight g B := by
  classical
  obtain ⟨C,hC,recover⟩ := affineChartGrid_height K 6 3
  obtain ⟨D,hD,values⟩ := weightedCubic_valuesHeight K 3 9 (by norm_num)
  refine ⟨C*D,one_le_mul_of_one_le_of_one_le hC hD,?_⟩
  intro g G v l B deg hom nz unit scale translated
  let P := linearPullback (translatedConeInput (l:K) v) G
  have hP : P.IsHomogeneous 3 := homogeneous_linearPullback _ hom
  have nP : P ≠ 0 := by
    intro h
    apply nz
    apply MvPolynomial.funext
    intro x
    let w : Vec K 7 := ![0,0,0,x 0,x 1,x 2,0]
    have entry : translatedConeInput (l:K) v w = x := by
      funext i
      fin_cases i <;> simp [translatedConeInput,w]
    simpa only [P,eval_linearPullback,entry,map_zero] using congrArg (eval w) h
  let I := Fin 6 → Fin 4
  let raw (p : I) : Vec ℕ 3 :=
    ![l*(p 0).val+(p 3).val,l*(p 1).val+(p 4).val,l*(p 2).val+(p 5).val]
  let x (p : I) (i : Fin 3) : 𝓞 K := raw p i
  let R := B^((finrank ℚ K:ℝ)⁻¹)
  have hR : 1 ≤ R := Real.one_le_rpow unit (by positivity)
  have fit (p : I) (i : Fin 3) (w : InfinitePlace K) : w (x p i:K) ≤ 9*R := by
    change w (algebraMap (𝓞 K) K (raw p i : 𝓞 K)) ≤ _
    rw [map_natCast,w.map_natCast]
    have bound (a b : Fin 4) : ((l*a.val+b.val:ℕ):ℝ) ≤ 9*R := by
      have ha : (a.val:ℝ) ≤ 3 := by exact_mod_cast (show a.val ≤ 3 by omega)
      have hb : (b.val:ℝ) ≤ 3 := by exact_mod_cast (show b.val ≤ 3 by omega)
      push_cast
      have prod := mul_le_mul scale ha (Nat.cast_nonneg a.val) (show 0 ≤ 2*R by linarith)
      linarith
    fin_cases i
    · exact bound (p 0) (p 3)
    · exact bound (p 1) (p 4)
    · exact bound (p 2) (p 5)
  let κ := algebraMap (𝓞 K) K
  have sample (p : I) : eval (affineChartGridPoint K p) P = (eval (x p) g : K) := by
    have coord (i : Fin 6) :
        affineChartGridPoint K p i.castSucc = ((p i).val : K) := Fin.snoc_castSucc ..
    have last : affineChartGridPoint K p (Fin.last 6) = 1 := Fin.snoc_last ..
    have input : translatedConeInput (l:K) v (affineChartGridPoint K p) = (κ ∘ x p) - v := by
      funext i
      have c0 := coord 0
      have c1 := coord 1
      have c2 := coord 2
      have c3 := coord 3
      have c4 := coord 4
      have c5 := coord 5
      fin_cases i <;> simp [translatedConeInput,κ,x,raw,Function.comp_def] at c0 c1 c2 c3 c4 c5 ⊢ <;>
        simp_all [Fin.last]
    change eval _ (linearPullback _ G) = κ (eval _ g)
    rw [eval_linearPullback,input,← translated,MvPolynomial.map_eval]
  have ny : (fun j ↦ eval (x j) g) ≠ 0 := by
    intro h
    apply nP
    apply affineChartGrid_detects P hP
    intro u
    rw [sample]
    exact (map_eq_zero_iff κ RingOfIntegers.coe_injective).mpr (congrFun h u)
  have count := values g B deg unit x fit ny
  have grid := recover P hP
  simp_rw [sample] at grid
  exact grid.trans ((mul_le_mul_of_nonneg_left count (zero_le_one.trans hC)).trans_eq (by ring))

end DimensionGrowth
