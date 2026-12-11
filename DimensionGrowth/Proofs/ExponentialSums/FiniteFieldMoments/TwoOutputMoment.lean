/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.InverseMomentPhase
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FourthMomentOrthogonality
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticSums
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import Mathlib.Algebra.CharP.Algebra

/-! The inverse sums with at least two independent binary outputs satisfy a fourth-moment bound
over all nine frequencies and every finite extension. The two contributions are bounded by `q^15`
and `18 q^15`. -/

public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

theorem twoOutputMoment_baseField (gauss : Claim.inverseDifference) {k : Type} [Field k] [Fintype k]
    (ψ : AddChar k ℂ) (A : Mat k 6) (b : Fin 6 → Poly k 2) (c : Poly k 3) (σ ρ p : k)
    (char : ringChar k ≠ 2) (nontriv : ψ ≠ 1) (hs : σ ≠ 0) (sym : A.IsSymm) (det : A.det ≠ 0)
    (hb : ∀ i, (b i).IsHomogeneous 2) (rank : 2 ≤ (binaryMomentRows b).rank) :
    ∑ v : Vec k 6, ∑ l : Vec k 3, ‖inverseSum ψ A b c σ ρ p v l‖^4 ≤ 19 * residueSize k^15 := by
  classical
  let q := residueSize k
  have hq : 0 ≤ q := by unfold q residueSize; positivity
  let M := binaryMomentRows b
  let u := momentLinearFrequency A M
  let g := inverseMomentWeight ψ A b c σ ρ p
  let Δ := signedDifference (k := k) (n := 3) (fun t ↦ (t 0)⁻¹)
  let nonzero (t : MomentTriple k) : ℝ := if Δ t.1 t.2.1 t.2.2 = 0 then 0 else
    ‖phaseSum ψ Set.univ (fun v ↦ -Δ t.1 t.2.1 t.2.2 / σ * quad A v + dot (u t.1 t.2.1 t.2.2) v)‖
  let S := binaryMomentMatches M
  let zero (t : MomentTriple k) : ℝ := if t ∈ S then q^6 else 0
  have two := Ring.two_ne_zero char
  have high : q^3 * (∑ t, nonzero t) ≤ q^15 := by
    simpa only [Fintype.sum_prod_type,nonzero,Δ,q] using gauss k ψ A nontriv char sym det u σ hs
  have count : (S.ncard : ℝ) ≤ 18*q^6 := by
    dsimp only [S,q,residueSize]
    exact_mod_cast binaryMomentMatches_count M two rank
  have low : q^3 * (∑ t, zero t) ≤ 18*q^15 := by
    have eq : (∑ t, zero t) = (S.ncard : ℝ)*q^6 := by
      have caseset : Finset.univ.filter (· ∈ S) = S.toFinite.toFinset := by
        ext t
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Set.Finite.mem_toFinset]
      simp only [zero,← Finset.sum_filter,caseset,Finset.sum_const,nsmul_eq_mul,
        ← Set.ncard_eq_toFinset_card]
    rw [eq]
    calc _ ≤ q^3 * ((18*q^6)*q^6) := by gcongr
         _ = _ := by ring
  simp_rw [inverseSum_fourier]
  apply (fourthMoment_normalOrthogonality ψ nontriv g).trans
  calc
    _ ≤ q^3 * ∑ t, (nonzero t + zero t) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq _)
      exact Finset.sum_le_sum fun ⟨x,y,z⟩ _ ↦ inverseMomentPhase_quadruple ψ nontriv A b c σ ρ p
        hs two sym det hb x y z
    _ = q^3 * (∑ t, nonzero t) + q^3 * (∑ t, zero t) := by rw [Finset.sum_add_distrib,mul_add]
    _ ≤ q^15 + 18*q^15 := add_le_add high low
    _ = _ := by dsimp [q]; ring

/-- The two independent binary output coefficients stay independent after
extension: a nonzero two-by-two minor of the three-column matrix survives. -/
theorem binaryMomentRows_extensionRank {k E : Type} [Field k] [Field E] {m : ℕ}
    (ι : k →+* E) (b : Fin m → Poly k 2) (rank : 2 ≤ (binaryMomentRows b).rank) :
    2 ≤ (binaryMomentRows (fun i ↦ MvPolynomial.map ι (b i))).rank := by
  classical
  let A := binaryMomentRows b
  obtain ⟨I,idx,inj,span,ind⟩ := exists_linearIndependent' k A.row
  let : Finite I := Finite.of_injective idx inj
  let := Fintype.ofFinite I
  have card : A.rank = Fintype.card I := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp ind,Set.finrank,span,A.finrank_span_range_row]
  let keep := (Fin.castLEEmb (card ▸ rank)).trans (Fintype.equivFin I).symm.toEmbedding
  let r := idx ∘ keep
  let rows := A.submatrix r id
  have hr : LinearIndependent k rows.transpose.col := ind.comp keep keep.injective
  obtain ⟨s,minor⟩ := exists_row_minor rows.transpose hr
  have nz : (A.submatrix r s).det ≠ 0 := by
    rw [← Matrix.det_transpose]
    exact minor
  have eq : (binaryMomentRows (fun i ↦ MvPolynomial.map ι (b i))).submatrix r s =
      ((binaryMomentRows b).submatrix r s).map ι := by
    ext i j
    exact coeff_map ..
  have extnz : ((binaryMomentRows (fun i ↦ MvPolynomial.map ι (b i))).submatrix r s).det ≠ 0 := by
    rw [eq]
    exact fun z ↦ (map_ne_zero ι).mpr nz ((ι.map_det (A.submatrix r s)).trans z)
  simpa only [Matrix.rank_of_det_ne_zero extnz,Fintype.card_fin] using
    Matrix.rank_submatrix_le (binaryMomentRows (fun i ↦ MvPolynomial.map ι (b i))) r s

/-- The nine-variable fourth-moment argument over every finite extension with its trace-induced
additive character. -/
theorem twoOutputMoment_of_inverseDifference (gauss : Claim.inverseDifference) : Claim.twoOutputMoment := by
  refine ⟨2,19,?_⟩
  intro k _ _ ch ψ A b c σ ρ p nontriv sym det scalars hb _ rank E _ _ _ _
  let ι := algebraMap k E
  have char : ringChar E ≠ 2 := by rw [← Algebra.ringChar_eq k E]; omega
  have ψE : extendChar (E := E) ψ ≠ 1 := by
    obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp nontriv
    obtain ⟨x,hx⟩ := Algebra.trace_surjective k E a
    exact AddChar.ne_one_iff.mpr ⟨x,by simpa [extendChar,hx] using ha⟩
  have hs : σ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul scalars)
  apply twoOutputMoment_baseField gauss (extendChar ψ) (A.map ι) _ _ _ _ _ char ψE
    ((map_ne_zero ι).mpr hs) (sym.map ι)
  · exact fun z ↦ (map_ne_zero ι).mpr det ((ι.map_det A).trans z)
  · exact fun i ↦ (hb i).map ι
  · exact binaryMomentRows_extensionRank ι b (binaryMomentRows_rank b hb rank)

theorem twoOutputMoment : Claim.twoOutputMoment := twoOutputMoment_of_inverseDifference inverseDifference

end DimensionGrowth
