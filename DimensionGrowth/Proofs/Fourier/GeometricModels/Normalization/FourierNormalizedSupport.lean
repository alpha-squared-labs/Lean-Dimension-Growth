/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierWeightedFiniteFibres
public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseHeart
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! The normalization in the ordinary support clause of FOURIER. The
input to the transform is the finite-fibre direct image shifted by the
dimension of the original domain. The transform carries its further
shift by the dimension of frequency space (Laumon, §1.2.1). -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated MvPolynomial Module
namespace DimensionGrowth
open EllipticArtinSchreier

variable {k : Type} [Field k] {p n m b : ℕ} (T : Twists k p n m)

private def frozenOutput (z : Vec (Alg k) p) (i : Fin m) : Poly (Alg k) n :=
  aeval (Fin.append (MvPolynomial.C ∘ z) X) (geometric (T.outputs i))

private theorem eval_frozenOutput (z : Vec (Alg k) p) (x : Vec (Alg k) n) (i : Fin m) :
    eval x (frozenOutput T z i) = T.D z x i := by
  change aeval (R := Alg k) x (aeval _ _) = _
  rw [comp_aeval_apply, aeval_eq_eval]
  unfold Twists.D
  congr 2
  funext j
  cases j using Fin.addCases <;> simp

/-- The polynomial output image of an arbitrary constructible fibre has
dimension at most that of the fibre. -/
theorem Twists.outputImage_dimension (z : Vec (Alg k) p) :
    affineDim (T.D z '' T.domain z) ≤ affineDim (T.domain z) := by
  apply (affineDim_mono (T := parametrizedImage (a := 0) (T.domain z) (frozenOutput T z)) ?_).trans
  · simpa using parametrizedImage_dimension (a := 0) (T.domain z) (frozenOutput T z)
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨x, hx, 0, ?_⟩
    rw [show Fin.append x (0 : Vec (Alg k) 0) = x from funext (Fin.append_left x 0)]
    exact funext (eval_frozenOutput T z x)

theorem Twists.outputFibre_complexity (size : T.size b) (z : Vec (Alg k) p) (y : Vec (Alg k) m) :
    ∃ c, complexity (T.domain z ∩ (T.D z ⁻¹' {y})) c := by
  classical
  let eq (i : Fin m) := frozenOutput T z i - MvPolynomial.C (y i)
  let U : Chart (Alg k) n := ⟨List.ofFn eq, []⟩
  obtain ⟨d, bounded⟩ := U.exists_bound
  have cut : U.carrier = T.D z ⁻¹' {y} := by
    ext x
    simp [U, Chart.carrier, eq, eval_frozenOutput, _root_.funext_iff, sub_eq_zero]
  rw [← cut]
  exact ⟨_, (T.baseFibre_complexity size z).inter (Chart.complexity_carrier bounded)⟩

variable [Fintype k]

/-- All positive compact groups of the actual input above an output
point vanish, even if the original domain has positive dimension. -/
theorem Twists.outputFibre_positiveVanishing (size : T.size b) (finite : T.finiteFibres)
    (z : Vec (Alg k) p) (y : Vec (Alg k) m) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (j : ℕ) :
    IsZero (geometricWeightedPolynomialCompactModule (T.domain z ∩ (T.D z ⁻¹' {y}))
      (T.phasePolynomial z 0) (T.kummerUnitPolynomial z) (T.outputFibre_complexity size z y)
      (fun x hx ↦ T.kummerUnitPolynomial_nonzero z size x hx.1) odd ι ψ (j+1)) := by
  apply geometricWeightedPolynomialCompactModule_zeroDimensional
  exact affineDim_le_of_dimAtMost (d := 0) (dimAtMost_zero_of_finite (finite z y))

/-- Geometric stalk support, in signed degree, of the putative direct
image before Fourier transformation, computed on actual output fibres. -/
def Twists.shiftedOutputSupport (size : T.size b) (z : Vec (Alg k) p) (e : ℕ)
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (j : ℤ) : Set (Vec (Alg k) m) :=
  {y | 0 ≤ j+e ∧ finrank Coeff (geometricWeightedPolynomialCompactModule
    (T.domain z ∩ (T.D z ⁻¹' {y})) (T.phasePolynomial z 0) (T.kummerUnitPolynomial z)
    (T.outputFibre_complexity size z y) (fun x hx ↦ T.kummerUnitPolynomial_nonzero z size x hx.1)
    odd ι ψ (j+e).toNat) ≠ 0}

theorem Twists.shiftedOutputSupport_dimension (size : T.size b) (finite : T.finiteFibres)
    (z : Vec (Alg k) p) (e : ℕ) (dim : affineDim (T.domain z) = ↑e)
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (j : ℤ) :
    dimAtMost (T.shiftedOutputSupport size z e odd ι ψ j) (-j) := by
  classical
  by_cases atInput : j = -(e : ℤ)
  · subst j
    rw [neg_neg]
    apply dimAtMost_of_affineDim_le
    apply (affineDim_mono (T := T.D z '' T.domain z) ?_).trans ((T.outputImage_dimension z).trans dim.le)
    intro y hy
    by_contra outside
    have empty : T.domain z ∩ (T.D z ⁻¹' {y}) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun x hx ↦ outside ⟨x, hx.1, hx.2⟩
    apply hy.2
    have iszero (S : Set (Vec (Alg k) n)) (h : S = ∅) (P Q : Poly (Alg k) n)
        (cx : ∃ u, complexity S u) (nz : ∀ x ∈ S, eval x Q ≠ 0) (d : ℕ) :
        IsZero (geometricWeightedPolynomialCompactModule S P Q cx nz odd ι ψ d) := by
      subst S
      simp [geometricWeightedPolynomialCompactModule, geometricPolynomialCompactModule, isZero_zero]
    let := ModuleCat.isZero_iff_subsingleton.mp (iszero _ empty (T.phasePolynomial z 0)
      (T.kummerUnitPolynomial z) (T.outputFibre_complexity size z y)
      (fun x hx ↦ T.kummerUnitPolynomial_nonzero z size x hx.1) (-(e : ℤ)+e).toNat)
    exact finrank_zero_of_subsingleton
  · apply Or.inl
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro y ⟨nonnegative, nonzero⟩
    have positive : 0 < (j+e).toNat := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
    apply nonzero
    rw [hd]
    let := ModuleCat.isZero_iff_subsingleton.mp (T.outputFibre_positiveVanishing size finite z y odd ι ψ d)
    exact finrank_zero_of_subsingleton

namespace Fourier
variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ j : ℤ, (shiftFunctor D j).Additive] [Pretriangulated D]

/-- Given the ordinary stalk comparisons before and after the transform,
the upper half of the perverse t-structure gives the ordinary support
bound. The signed index also treats an empty support beyond `m+e`. -/
theorem ordinarySupport_of_normalizedTransform (t : TStructure D) (F : D ⥤ D)
    [F.CommShift ℤ] [F.IsTriangulated] [F.RightTExact t t]
    (support : D → ℤ → Set (Vec (Alg k) m))
    (upper : ∀ X, t.IsLE X 0 ↔ ∀ j, dimAtMost (support X j) (-j))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
    (size : T.size b) (finite : T.finiteFibres) (z : Vec (Alg k) p) {e i : ℕ} (dim : affineDim (T.domain z) = ↑e)
    (high : e ≤ i) (X : D)
    (source : ∀ j, support X j = T.shiftedOutputSupport size z e odd ι ψ j)
    (stalk : {w | finrank Coeff (T.boundedWeightedCompactModule odd ι ψ i size z w) ≠ 0} ⊆
      support (F.obj X) ((i : ℤ)-m-e)) :
    codimAtLeast {w | finrank Coeff (T.boundedWeightedCompactModule odd ι ψ i size z w) ≠ 0} (i-e) := by
  have hX : t.IsLE X 0 := (upper X).mpr fun j ↦
    source j ▸ T.shiftedOutputSupport_dimension size finite z e dim odd ι ψ j
  have bound := (upper _).mp (Functor.isLE_obj F t t X 0) ((i : ℤ)-m-e)
  rcases bound with empty | ⟨a, dimA, cap⟩
  · exact Or.inl (Set.subset_empty_iff.mp (empty ▸ stalk))
  · refine Or.inr ⟨by omega, (affineDim_mono stalk).trans (dimA.le.trans ?_)⟩
    exact_mod_cast (show a ≤ m-(i-e) by omega)

end Fourier
end DimensionGrowth
