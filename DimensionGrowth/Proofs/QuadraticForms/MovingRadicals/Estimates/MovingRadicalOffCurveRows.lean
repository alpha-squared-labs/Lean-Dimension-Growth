/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalPairCentreCount
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalScalarCodimension
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow

/-! Outside the all-directions frequency space, an active quadratic
output leaves a bounded set of actual centres. The column support on
each scalar slice therefore supplies the full finite-centre row. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay
variable {k : Type} [Field k] [Fintype k] {N r : ℕ}

@[expose] def offCurveTerm (P : Pencil k N) (F : Poly k (N+2)) (ψ : AddChar k ℂ)
    (mask : Vec k 2 → Prop) (M : EndpointOpen k) (z : Vec k ((N+2)+(N+2))) (a : Vec k 2) : ℂ :=
  if pairFrequency F (front z) (back z) a∉curveFrequencySpace P M.test then
    genericPairTerm ψ F mask M.test (front z) (back z) a else 0

/-- Projection of any part of the original scalar pair supported on
the principal-column incidence, with a fixed-scalar norm bound. -/
theorem projectedColumnRows (N r : ℕ) (β A : ℝ) (nn : 0≤A)
    (small : 6*(β-1)≤5*(N:ℝ)-6) (large : 6*β-(N-(r+2):ℕ)≤5*(N:ℝ)-6) :
    ∃ (C : ℝ) (d : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k]
      (P : Pencil k N) (I : Fin r ↪ Fin N) (F : Poly k (N+2)),F.IsHomogeneous 3 →
      ∀ (T : Vec k ((N+2)+(N+2)) → Vec k 2 → ℂ),
        (∀ z a,T z a≠0 → a∈columnScalarFibre P I F z) → (∀ z a,‖T z a‖≤A*residueSize k^β) →
        fitsFifth (fun z ↦ if front (n:=N+2) z=0 then 0 else scalarPlaneAverage (T z)) C d := by
  obtain ⟨b,size⟩ := columnScalarFibre_complexity N r
  obtain ⟨C,d,nc,proj⟩ := scalarPlaneAverage_fitsFifth projectScalarStrata (N+2) b (N-(r+2))
    (by omega) (β-1) β A nn (by push_cast;linarith) (by push_cast;linarith)
  refine ⟨C,d,nc,?_⟩
  intro k _ _ P I F hom T support each
  let ι := algebraMap k (Alg k)
  let S := columnScalarFibre (P.mapCoefficients ι) I (geometric F)
  have est := proj k S T (size _ _ I _ (hom.map ι)) (columnScalarFibre_codimension _ I _ (hom.map ι))
    (fun z ↦ average_norm_le _ _ ((sum_le_sum (fun a _ ↦ each z a)).trans_eq (by simp [Vec,residueSize])))
    (fun z a ↦ by simpa only [sub_add_cancel] using each z a) (fun z a absent ↦ by
      have zero : T z a=0 := by
        by_contra nz
        exact absent (columnScalarFibre_map I F P z a (support z a nz))
      rw [zero,norm_zero];exact mul_nonneg nn (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  apply est.of_norm_le
  intro z;split_ifs <;> simp

/-- For every rank r≥4 the finite-direction, finite-scale contribution
is affordable after projection of the two original endpoint scalars. -/
theorem offCurve_activeRows (N r : ℕ) (four : 4≤r) (size : N≤3*r) :
    ∃ (C : ℝ) (d : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (P : Pencil k N) (I : Fin r ↪ Fin N) (F : Poly k (N+2)),F.IsHomogeneous 3 →
      (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
      ∀ (mask : Vec k 2 → Prop) (M : EndpointOpen k),
      (∀ t,M.test t → (P.matrix t).rank=r ∧ ((P.matrix t).submatrix I I).det≠0) →
      (∀ t,M.test t → eta P t≠0) → ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 →
        fitsFifth (fun z ↦ if front (n:=N+2) z=0 then 0 else scalarPlaneAverage (offCurveTerm P F ψ mask M z)) C d := by
  let β := (N:ℝ)-r/2
  let A : ℝ := (r+3)*2
  have f : (4:ℝ)≤r := by exact_mod_cast four
  have b : (N:ℝ)≤3*r := by exact_mod_cast size
  have jr : 6*β-(N-(r+2):ℕ)≤5*(N:ℝ)-6 := by
    by_cases le : r+2≤N
    · simp only [Nat.cast_sub le,Nat.cast_add,Nat.cast_ofNat,β];linarith
    · have hi : (N:ℝ)≤r+2 := by exact_mod_cast (by omega : N≤r+2)
      rw [show N-(r+2)=0 by omega];dsimp [β];push_cast;linarith
  obtain ⟨C,d,nc,rows⟩ := projectedColumnRows N r β A (by dsimp [A];positivity) (by dsimp [β];linarith) jr
  refine ⟨C,d,nc,?_⟩
  intro k _ _ _ _ P I F hom model mask M chart active ψ nt odd
  apply rows k P I F hom
  · intro z a nz
    unfold offCurveTerm at nz
    by_cases miss : pairFrequency F (front z) (back z) a∉curveFrequencySpace P M.test
    · rw [ite_eq_left miss] at nz
      have h := genericPairTerm_support ψ nt odd hom P model mask M.test (fun t ht ↦ (chart t ht).1)
        I (fun t ht ↦ (chart t ht).2) (front z) (back z) a nz
      rwa [show Fin.append (front (n:=N+2) z) (back (m:=N+2) z)=z from Fin.append_castAdd_natAdd] at h
    · exact (nz (ite_eq_right miss)).elim
  · intro z a
    have dead : ‖(0:ℂ)‖≤A*residueSize k^β := norm_zero.trans_le (mul_nonneg (by dsimp [A];positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    by_cases yes : a 0*a 1*(a 0+a 1)≠0
    swap
    · simpa only [offCurveTerm,genericPairTerm,ite_eq_right yes,ite_self] using dead
    let ν := pairFrequency F (front z) (back z) a
    by_cases miss : ν∉curveFrequencySpace P M.test
    swap
    · rw [offCurveTerm,ite_eq_right miss];exact dead
    rw [offCurveTerm,ite_eq_left miss]
    have cnt := (actualCentres_offCurve P I M chart (Or.inr active) ν miss _ (mul_ne_zero_iff.mp yes).2).2 active
    exact (genericPairTerm_card ψ nt odd hom P model mask M (fun t ht ↦ (chart t ht).1) _ _ a).trans
      (mul_le_mul_of_nonneg_right (by change ((actualCentres P M (a 0+a 1) ν).card:ℝ)≤((r:ℝ)+3)*2;exact_mod_cast cnt) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end DimensionGrowth.MovingRadical
