/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianUnitPencil
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitPairErrors

/-! The nonzero double transform for nonsingular Hermitian shifts and
frequencies, with the four exceptional sets tested on the original
matrix product over the quadratic extension. -/

public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

theorem hermitianFrame_errorNorm [NeZero (2:E)] (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (h a : Vec k 9) (D I : ℝ) (mix : ∀ χ : AddChar k ℂ,χ≠1 → ‖hermitianFrameMixed χ F U a h‖≤D)
    (joint : ‖hermitianFrameIntersection ψ U a h‖≤I) :
    let q : ℝ := Fintype.card k
    let Q : ℂ := Fintype.card k
    let S := determinantPairedCorrelation ψ (hermitianFramePair U) (centered F Set.univ)
    ‖Q^9*S h a-Q^8*S a h‖≤2*q^4*D+I := by
  intro q Q S
  let phase := ψ (-hermitianFramePair U h a)
  let M := hermitianFrameMixed ψ F U a h+phase*hermitianFrameMixed ψ⁻¹ F U a h
  have eq : Q^9*S h a-Q^8*S a h=Q^4*M+hermitianFrameIntersection ψ U a h := by
    have expand := hermitianFrame_pairExpansion deg F U pres ψ nt h a
    change Q^9*S h a=Q^8*S a h+Q^4*M+_ at expand
    rw [expand]
    ring
  have bound : ‖M‖≤D+D := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,show ‖phase‖=1 from AddChar.norm_apply ..,one_mul]
    exact add_le_add (mix _ nt) (mix _ (inv_ne_one.mpr nt))
  rw [eq]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_pow,show ‖Q‖=q from Complex.norm_natCast _]
  calc
    _ ≤ q^4*(D+D)+I := by gcongr
    _ = _ := by ring

theorem hermitianFrame_unitPairBound [NeZero (2:E)] (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (h a : Vec k 9) (hu : IsUnit (U h).det) (au : IsUnit (U a).det) (e : ℕ)
    (cap : ∀ z : E,z≠0 → ‖hermitianLowWeight k (U a*U h-z • 1)‖≤(Fintype.card k:ℝ)^e) :
    ‖determinantPairedCorrelation ψ (hermitianFramePair U) (centered F Set.univ) h a‖≤
      16*(Fintype.card k:ℝ)^(3+e) := by
  let S := determinantPairedCorrelation ψ (hermitianFramePair U) (centered F Set.univ)
  let q : ℝ := Fintype.card k
  let Q : ℂ := Fintype.card k
  have reverse (z : E) : (U h*U a-z • 1).rank=(U a*U h-z • 1).rank := by
    have eq : (U h*U a-z • 1)*U h=U h*(U a*U h-z • 1) := by
      rw [sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,Matrix.mul_assoc]
    exact ((rank_mul_eq_left_of_isUnit_det (U h) _ hu).symm.trans (congrArg Matrix.rank eq)).trans
      (rank_mul_eq_right_of_isUnit_det (U h) _ hu)
  have err (x y : Vec k 9) (yu : IsUnit (U y).det)
      (upper : ∀ z : E,z≠0 → ‖hermitianLowWeight k (U x*U y-z • 1)‖≤q^e) :
      ‖Q^9*S x y-Q^8*S y x‖≤q^9*(8*q^(3+e)) := by
    apply (hermitianFrame_errorNorm deg F U pres ψ nt x y (4*q^(8+e)) 0
      (fun χ nz ↦ hermitianFrame_mixedUnit deg F U pres χ nz y x yu e upper)
      (by rw [hermitianFrame_intersectionUnit ψ U y x yu,norm_zero])).trans_eq
    dsimp only [q]
    rw [pow_add,pow_add]
    ring
  have first := err h a au (fun z nz ↦ (hermitianLowWeight_eq_of_rank (k:=k) (reverse z)) ▸ cap z nz)
  have second := err a h hu cap
  have pair := (determinantReciprocal_normBound k (S h a) (S a h) (8*q^(3+e)) (by dsimp [q]; positivity)
    first second).1
  change ‖S h a‖≤16*q^(3+e)
  linarith

/-- In odd characteristic the original quadratic presentation has the
bounds 16q³ for a squarefree spectrum, 16q⁴ for a repeated nonscalar
spectrum and 16q⁵ for a scalar product, for every finite residue field. -/
theorem matrixPresentation_hermitianFullRankEstimate [NeZero (2:E)] (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (h l : Vec k 9) (A : Mat E 3) (fixed : frobeniusAdj (k:=k) A=A)
    (trace : ∀ x,algebraMap k E (dot l x)=(A*U x).trace) (hu : IsUnit (U h).det) (au : IsUnit A.det) :
    ‖correlationFT ψ (centered F Set.univ) h l‖≤16*(residueSize k^3+
      ∑ i ∈ Finset.Icc 4 7,if detExceptional i (U h) A then residueSize k^i else 0) := by
  obtain ⟨a,rfl,pair⟩ := hermitianFrame_pairTrace F U pres ψ h l A fixed trace
  let J := U a*U h
  let q := residueSize k
  let row (i : ℕ) : ℝ := if detExceptional i (U h) (U a) then q^i else 0
  have one : 1≤q := by dsimp [q,residueSize]; exact_mod_cast (Fintype.card_pos (α:=k))
  have nn (i : ℕ) (_ : i∈Finset.Icc 4 7) : 0≤row i := by dsimp only [row,q,residueSize]; split_ifs <;> positivity
  have cover (i : ℕ) (mem : i∈Finset.Icc 4 7) (ex : detExceptional i (U h) (U a)) :
      q^i≤q^3+∑ j ∈ Finset.Icc 4 7,row j := by
    have b := Finset.single_le_sum (f:=row) nn mem
    rw [show row i=q^i from ite_eq_left ex] at b
    exact b.trans (le_add_of_nonneg_left (pow_nonneg (zero_le_one.trans one) 3))
  rw [pair]
  have applyLevel (e : ℕ) (bounds : ∀ z : E,z≠0 → ‖hermitianLowWeight k (J-z • 1)‖≤q^e)
      (budget : q^(3+e)≤q^3+∑ i ∈ Finset.Icc 4 7,row i) :
      ‖determinantPairedCorrelation ψ (hermitianFramePair U) (centered F Set.univ) h a‖≤
        16*(q^3+∑ i ∈ Finset.Icc 4 7,row i) :=
    (hermitianFrame_unitPairBound deg F U pres ψ nt h a hu au e bounds).trans
      (mul_le_mul_of_nonneg_left budget (by norm_num))
  by_cases simple : Squarefree J.charpoly
  · exact applyLevel 0 (fun z _ ↦ by simpa using hermitianLowWeight_simple (k:=k) J simple z)
      (le_add_of_nonneg_right (Finset.sum_nonneg nn))
  by_cases scalar : ∃ c : E,J=c • 1
  · exact applyLevel 2 (fun _ _ ↦ hermitianLowWeight_bound _)
      ((pow_le_pow_right₀ one (show 5≤6 by decide)).trans (cover 6 (by decide) (Or.inr (Or.inr (Or.inl ⟨hu.ne_zero,scalar⟩)))))
  · exact applyLevel 1 (fun z _ ↦ by simpa [q,residueSize] using hermitianLowWeight_nonscalar (k:=k) J scalar z)
      (cover 4 (by decide) (Or.inr simple))

end DimensionGrowth
