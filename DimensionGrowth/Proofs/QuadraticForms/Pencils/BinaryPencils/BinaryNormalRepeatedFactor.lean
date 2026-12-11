/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.MixedPolarFrameHeights
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilGramQuotient
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import Mathlib.Algebra.MvPolynomial.Division

/-! If a binary form in the original normal covectors has too little
coefficient height to pay twice for their Plücker height, its short
normal is a linear factor of multiplicity at least degree minus one. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem binary_cofactor_budget (L : Fin 2 → ℝ) (unit : ∀ i, 1≤L i) (order : L 0≤L 1)
    {p q d : ℕ} (total : p+q=d) (degree : 4≤d) (two : 2≤q) :
    (cofactorWidth L 0)^p*(cofactorWidth L 1)^q ≤ (L 0*L 1)^(d-2) := by
  have h0 : 0≤L 0 := zero_le_one.trans (unit 0)
  have h1 : 0≤L 1 := zero_le_one.trans (unit 1)
  have co0 : cofactorWidth L 0=L 1 := by simp [cofactorWidth,Finset.univ_fin2]
  have co1 : cofactorWidth L 1=L 0 := by
    rw [cofactorWidth,show (Finset.univ : Finset (Fin 2)).erase 1={0} by decide,Finset.prod_singleton]
  rw [co0,co1,mul_pow]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le two
  rw [pow_add,show d-2=p+j by omega]
  calc
    _ = L 0^2*(L 1^p*L 0^j) := by ring
    _ ≤ L 0^2*(L 1^p*L 1^j) := by gcongr
    _ ≤ _ := by
      rw [←pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (unit 0) (by omega)) (pow_nonneg h1 _)

/-- For every homogeneous form of degree at least four on a rational
normal two-space, a single coefficient with second exponent at least
two pays for two copies of the original tangent-space height.
Otherwise the first rational normal divides the form to order d−1. -/
theorem binaryNormal_height_or_repeatedFactor (K : Type) [Field K] [NumberField K] (n d : ℕ) (high : 4≤d) :
    ∃ C≥(1:ℝ), ∀ (S : Submodule K (Vec K n)) (D : Poly K n), finrank K S+2=n →
      D.IsHomogeneous d → (∀ v w : Vec K n, v-w∈S → eval v D=eval w D) →
      planeHeight S^2≤C*coeffHeight D ∨
        ∃ a : Vec K n, a≠0 ∧ S≤(dotProductEquiv K _ a).ker ∧ (linForm a)^(d-1)∣D := by
  classical
  obtain ⟨c,hc,frame⟩ := mixedCofactor_height K n 2 d
  obtain ⟨m,hm,minima⟩ := latticeMinima K n
  let k := 4*m
  have hk : 1≤k := by dsimp only [k]; linarith
  refine ⟨c*k^(d-2),one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hk),?_⟩
  intro S D sd hom invariant
  let U := coordinateAnnihilator S
  have dim := coordinateAnnihilator_rank S
  have ud : finrank K U=2 := by change finrank K S+finrank K U=n at dim; omega
  obtain ⟨basis,box⟩ := relativeMinimumBasis U
  let b := basis.reindex (finCongr ud)
  let L (i : Fin 2) := 2*relMinimum U (i.val+1)
  let A := Matrix.of (fun i ↦ (b i : Vec K n))
  have unit (i) : 1≤L i := by
    have h := relMinimum_one_le U (j:=i.val+1) (by omega) (by omega)
    dsimp only [L]
    linarith
  have order : L 0≤L 1 := mul_le_mul_of_nonneg_left (relMinimum_mono U (by decide) (by omega)) (by norm_num)
  have box' (i : Fin 2) : (b i : Vec K n)∈integralBox K n (L i) := by
    simpa only [b,L,Basis.reindex_apply,finCongr_symm,finCongr_apply,Fin.val_cast] using box ((finCongr ud).symm i)
  have short : L 0*L 1≤k*planeHeight U := by
    have bound := (minima U).2.1
    change (∏ i : Fin (finrank K U), relMinimum U (i.val+1)) ≤ m*planeHeight U at bound
    rw [ud,Fin.prod_univ_two] at bound
    change (2*relMinimum U 1)*(2*relMinimum U 2)≤(4*m)*planeHeight U
    linarith only [show 4*(relMinimum U 1*relMinimum U 2)≤4*(m*planeHeight U) from
      mul_le_mul_of_nonneg_left bound (by norm_num)]
  have ker : A.mulVecLin.ker=S := by
    rw [←coordinateAnnihilator_frame,show Submodule.span K (Set.range A.row)=U from subspaceBasis_span b]
    exact coordinateAnnihilator_involutive S
  have ind : LinearIndependent K A.row := b.linearIndependent.map' U.subtype U.ker_subtype
  obtain ⟨g,gh,eq⟩ := homogeneousQuotient_on_cosets D hom A.mulVecLin ind.mulVec_surjective
    (fun v w h ↦ invariant v w (ker ▸ h))
  by_cases large : ∃ e∈g.support, 2≤e 1
  · obtain ⟨e,he,two⟩ := large
    left
    let l : List (Fin 2) := List.replicate (e 0) 0 ++ List.replicate (e 1) 1
    have total : e 0+e 1=d := by
      have deg := gh (mem_support_iff.mp he)
      simpa [Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_two] using deg
    have len : l.length=d := by simpa [l] using total
    have rep : (l.map fun i ↦ Finsupp.single i 1).sum=e := by
      ext i
      fin_cases i <;> simp [l,List.sum_replicate]
    have budget := frame U b L unit box' g l len gh (rep ▸ mem_support_iff.mp he)
    have w : (l.map (cofactorWidth L)).prod≤(L 0*L 1)^(d-2) := by
      simpa [l,List.prod_replicate] using binary_cofactor_budget L unit order total high two
    have J : 0<planeHeight U := Height.mulHeight_pos _
    rw [←coordinateAnnihilator_height S]
    change planeHeight U^2≤_
    apply (mul_le_mul_iff_left₀ (pow_pos J (d-2))).mp
    calc
      _ = planeHeight U^d := by rw [←pow_add,show 2+(d-2)=d by omega]
      _ ≤ c*coeffHeight D*(l.map (cofactorWidth L)).prod := eq.symm ▸ budget
      _ ≤ c*coeffHeight D*(k*planeHeight U)^(d-2) := by
        apply mul_le_mul_of_nonneg_left
          (w.trans (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans (unit 0)) (zero_le_one.trans (unit 1))) short _))
        exact mul_nonneg (zero_le_one.trans hc) (Height.mulHeight_pos _).le
      _ = _ := by rw [mul_pow]; ring
  · right
    push Not at large
    have divides : (X (0:Fin 2) : Poly K 2)^(d-1)∣g := by
      rw [g.as_sum,X_pow_eq_monomial]
      apply Finset.dvd_sum
      intro e he
      apply monomial_dvd_monomial.mpr
      refine ⟨Or.inr ?_,one_dvd _⟩
      have total : e 0+e 1=d := by
        simpa [Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_two] using gh (mem_support_iff.mp he)
      have small := large e he
      intro i
      fin_cases i <;> simp
      omega
    refine ⟨A.row 0,ind.ne_zero 0,(fun x hx ↦ (mem_coordinateAnnihilator S _).mp (b 0).property x hx),?_⟩
    rw [eq]
    change (linForm (A 0))^(d-1) ∣ linearPullback A.mulVecLin g
    simpa only [map_pow,linearPullback,aeval_X,Matrix.toMatrix'_mulVecLin] using map_dvd (linearPullback A.mulVecLin) divides

end DimensionGrowth
