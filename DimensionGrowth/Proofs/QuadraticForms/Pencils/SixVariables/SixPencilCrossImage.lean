/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixPencilRadicalSpan
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftRanks

/-! On the span of the generic radicals the images of all nonzero
members are the same. Choosing a finite set of actual radical vectors
avoids a normal-form assumption on the polynomial kernel. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] {m : ℕ}

private theorem radicalColumn_multiple (P : Pencil k m) (p u : Vec k 2)
    (indep : p 0*u 1-p 1*u 0≠0) {v : Vec k m} (kill : (P.matrix p) *ᵥ v=0) (t : Vec k 2) :
    ∃ b : k, (P.matrix t) *ᵥ v=b • ((P.matrix u) *ᵥ v) := by
  obtain ⟨a,b,rfl⟩ := parameterCoordinates p u indep t
  exact ⟨b,by rw [P.matrix_combination,add_mulVec,smul_mulVec,smul_mulVec,kill,smul_zero,zero_add]⟩

private theorem imageSize_atMaximum (P : Pencil k m) (p : Vec k 2)
    (maximum : ∀ t, (P.matrix t).rank ≤ (P.matrix p).rank) :
    finrank k (P.maximalRadicalSpan.map (P.matrix p).mulVecLin) +
      finrank k (P.matrix p).mulVecLin.ker = finrank k P.maximalRadicalSpan := by
  have eq := subspace_map_nullity (P.matrix p).mulVecLin P.maximalRadicalSpan
  have meet : P.maximalRadicalSpan ⊓ (P.matrix p).mulVecLin.ker = (P.matrix p).mulVecLin.ker :=
    inf_eq_right.mpr (P.kernel_le_maximalRadicalSpan p maximum)
  rwa [meet] at eq

/-- The common image of all nonzero pencil members on the generic
radical span has dimension equal to the dimension of that span minus
the generic nullity. Its annihilator contains the whole span. -/
theorem maximalRadicalSpan_crossImage [CharZero k] (P : Pencil k m) (minimum : P.minRank 3) :
    ∃ A : Submodule k (Vec k m),
      (∀ t : Vec k 2, t ≠ 0 → P.maximalRadicalSpan.map (P.matrix t).mulVecLin=A) ∧
      P.maximalRadicalSpan ≤ coordinateAnnihilator A ∧
      ∀ p : Vec k 2, (∀ t, (P.matrix t).rank ≤ (P.matrix p).rank) →
        finrank k A+finrank k (P.matrix p).mulVecLin.ker=finrank k P.maximalRadicalSpan := by
  classical
  let W := P.maximalRadicalSpan
  let T := {x | ∃ p : Vec k 2, (∀ t, (P.matrix t).rank ≤ (P.matrix p).rank) ∧ x ∈ (P.matrix p).mulVecLin.ker}
  obtain ⟨S,subset,_,spans,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn k T
  change Submodule.span k (S : Set (Vec k m))=W at spans
  choose p maxp kill using fun j : S ↦ subset j.property
  have nonzero (t : Vec k 2) (maxt : ∀ u, (P.matrix u).rank ≤ (P.matrix t).rank) : t≠0 := by
    rintro rfl
    have bd := (minimum ![1,0] (fun h ↦ by simpa using congrFun h 0)).trans (maxt _)
    simp [matrix] at bd
  let f := ∏ j : S, parameterDetPolynomial (p j)
  have nf : f≠0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ parameterDetPolynomial_ne_zero (nonzero _ (maxp j))
  obtain ⟨u,hit,maxu⟩ := P.maximalMember_avoiding f nf
  have transverse (j : S) : p j 0*u 1-p j 1*u 0≠0 := by
    have product : (∏ l : S, eval u (parameterDetPolynomial (p l))) ≠ 0 := by simpa only [f,map_prod] using hit
    exact (eval_parameterDetPolynomial (p j) u).symm.trans_ne (Finset.prod_ne_zero_iff.mp product j (Finset.mem_univ _))
  let A := W.map (P.matrix u).mulVecLin
  have dominates (z : Vec k 2) (hz : ∀ j : S, p j 0*z 1-p j 1*z 0≠0) (t : Vec k 2) :
      W.map (P.matrix t).mulVecLin ≤ W.map (P.matrix z).mulVecLin := by
    conv_lhs => rw [←spans,Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    let j : S := ⟨v,hv⟩
    obtain ⟨b,mult⟩ := radicalColumn_multiple P (p j) z (hz j) (kill j) t
    change (P.matrix t) *ᵥ v ∈ _
    rw [show (P.matrix t) *ᵥ v=b • ((P.matrix z) *ᵥ v) from mult]
    exact Submodule.smul_mem _ b ⟨v,spans ▸ Submodule.subset_span hv,rfl⟩
  have images (t : Vec k 2) (nt : t≠0) : W.map (P.matrix t).mulVecLin=A := by
    have le := dominates u transverse t
    by_cases maxt : ∀ z, (P.matrix z).rank ≤ (P.matrix t).rank
    · have same := (maxt u).antisymm (maxu t)
      have d₁ := (P.matrix u).mulVecLin.finrank_range_add_finrank_ker
      have d₂ := (P.matrix t).mulVecLin.finrank_range_add_finrank_ker
      rw [finrank_range_mulVecLin,finrank_fin_fun] at d₁ d₂
      rw [same] at d₁
      have ker := Nat.add_left_cancel (d₁.trans d₂.symm)
      have x := imageSize_atMaximum P u maxu
      have y := imageSize_atMaximum P t maxt
      rw [ker] at x
      exact Submodule.eq_of_le_of_finrank_le le (Nat.add_right_cancel (x.trans y.symm)).le
    · apply le.antisymm (dominates t (fun j eq ↦ maxt ?_) u)
      obtain ⟨a,na,same⟩ := binaryProportional (nonzero _ (maxp j)) nt eq
      intro z
      rw [same,show P.matrix (a • p j)=a • P.matrix (p j) from by simpa using P.matrix_combination (p j) (p j) a 0,
        Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero na)]
      exact maxp j z
  refine ⟨A,images,?_,fun p mp ↦ (images p (nonzero p mp)) ▸ imageSize_atMaximum P p mp⟩
  intro x hx
  apply (mem_coordinateAnnihilator A x).mpr
  rintro _ ⟨v,hv,rfl⟩
  exact P.maximalRadicalSpan_isotropic minimum u x v hx hv

end DimensionGrowth.Pencil
