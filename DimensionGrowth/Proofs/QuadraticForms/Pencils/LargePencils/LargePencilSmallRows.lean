/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilResidueRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilFixedPairBound
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow

/-! The regular-centre rows in widths seven and eight, using the original two endpoint scalars. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.Pencil

/-- At each fixed pair of scalars the exceptional bases have codimension at least
`j` in the original joint space of displacements and frequencies. -/
def smallPairExceptional (m j : ℕ) (α : ℝ) : Prop :=
  ∃ (A : ℝ) (b p₀ : ℕ), 0 ≤ A ∧ ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (P : Pencil k m) (F : Poly k (m+2)) (ψ : AddChar k ℂ), ψ ≠ 1 → geoForm 3 F → P.regular →
      (∀ t : Vec (Alg k) 2, t ≠ 0 → 3 ≤ (t 0 • P.M₀.map (algebraMap k (Alg k)) +
        t 1 • P.M₁.map (algebraMap k (Alg k))).rank) →
      (∀ x t, eval (Fin.append x t) F = quad (P.matrix t) x +
        dot (fun i ↦ eval t (P.b i)) x + eval t P.C) →
      ∃ S : Vec (Alg k) ((m+2)+(m+2)) → Set (Vec (Alg k) 2),
        complexity (joint S) b ∧ (∀ a, codimAtLeast {z | a ∈ S z} j) ∧
        ∀ (z : Vec k ((m+2)+(m+2))) (a : Vec k 2), front (n:=m+2) z ≠ 0 →
          ¬geomGrid (S (extendVec (algebraMap k (Alg k)) z)) a →
          ‖regularPairTerm ψ F P (front z) (back z) a‖ ≤ A * residueSize k ^ α

/-- Bound on the whole normalized regular-centre sum, including the full-dimensional
exceptional scalar fibres. Only nonzero original displacements contribute. -/
def smallRegularAverage (m : ℕ) (β : ℝ) : Prop :=
  ∃ (A : ℝ) (p₀ : ℕ), 0 ≤ A ∧ ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
    ∀ (P : Pencil k m) (F : Poly k (m+2)) (ψ : AddChar k ℂ), ψ ≠ 1 → geoForm 3 F → P.regular →
      (∀ t : Vec (Alg k) 2, t ≠ 0 → 3 ≤ (t 0 • P.M₀.map (algebraMap k (Alg k)) +
        t 1 • P.M₁.map (algebraMap k (Alg k))).rank) →
      (∀ x t, eval (Fin.append x t) F = quad (P.matrix t) x +
        dot (fun i ↦ eval t (P.b i)) x + eval t P.C) →
      ∀ h w, h ≠ 0 → ‖regularCentrePiece ψ F P h w‖ ≤ A * residueSize k ^ β

abbrev sevenRegularAverage := smallRegularAverage 7 5

private theorem smallNonoppositeRows (projection : Claim.projectScalarStrata) (poles : Claim.pencilRows)
    {m j : ℕ} (wide : 7 ≤ m) (cap : j ≤ (m+2)+(m+2)) {α β : ℝ}
    (pairWidth : (m:ℝ)/2+2 ≤ α+1) (budget₀ : 6*α ≤ 5*((m+2:ℕ):ℝ)-16)
    (budget₁ : 6*β-j ≤ 5*((m+2:ℕ):ℝ)-16)
    (exceptional : smallPairExceptional m j α) (average : smallRegularAverage m β) :
    RegularPencil.effectiveNonoppositeRows m := by
  obtain ⟨A,b,pA,nnA,exception⟩ := exceptional
  obtain ⟨B,pB,nnB,full⟩ := average
  let D := max 1 (max A B)
  have one : 1 ≤ D := le_max_left ..
  have pos : 0 ≤ D := zero_le_one.trans one
  obtain ⟨C,d,nnC,project⟩ := scalarPlaneAverage_fitsFifth projection (m+2) b j cap α β D pos budget₀ budget₁
  obtain ⟨U,e,pU,pole⟩ := poles m wide
  refine ⟨max 0 U + C,e+d,max (max 3 pU) (max pA pB),add_nonneg (le_max_left ..) nnC,?_⟩
  intro k _ _ high P F ψ nt geo reg ranks model S
  have hU := (le_max_left ..).trans_lt high
  have hAB := (le_max_right ..).trans_lt high
  have char : 3 < ringChar k := (le_max_left ..).trans_lt hU
  have nz (i : ℕ) (lo : 0 < i) (hi : i ≤ 3) : (i:k) ≠ 0 := fun h ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k i).mp h))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  have frame (x : Vec k m) (t : Vec k 2) := model (Fin.append x t)
  have head (x : Vec k m) (t : Vec k 2) : front (n:=2) (Fin.append x t)=x := funext fun _ ↦ Fin.append_left ..
  have tail (x : Vec k m) (t : Vec k 2) : back (m:=m) (Fin.append x t)=t := funext fun _ ↦ Fin.append_right ..
  simp only [head,tail] at frame
  obtain ⟨Z,cx,cod,off⟩ := exception k ((le_max_left ..).trans_lt hAB) P F ψ nt geo reg ranks frame
  have top := full k ((le_max_right ..).trans_lt hAB) P F ψ nt geo reg ranks frame
  let T (z : Vec k ((m+2)+(m+2))) (a : Vec k 2) :=
    if front (n:=m+2) z = 0 then 0 else regularPairTerm ψ F P (front z) (back z) a
  have actual (z : Vec k ((m+2)+(m+2))) :
      scalarPlaneAverage (T z) = if front (n:=m+2) z = 0 then 0 else regularCentrePiece ψ F P (front z) (back z) := by
    by_cases zero : front (n:=m+2) z = 0
    · simp [T,zero,scalarPlaneAverage]
    · simpa only [T,zero,ite_false] using (regularCentre_eq_average ψ F P (front z) (back z)).symm
  have qo : 1 ≤ residueSize k := by
    change (1:ℝ) ≤ (Fintype.card k:ℝ)
    exact_mod_cast (show 1 ≤ Fintype.card k from Fintype.card_pos)
  have raise {c x : ℝ} (h : c ≤ D) := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (zero_le_one.trans qo) x)
  have regular := project k Z T cx cod (fun z ↦ by
    rw [actual]
    split_ifs with zero
    · simpa only [norm_zero] using mul_nonneg pos (Real.rpow_nonneg (zero_le_one.trans qo) β)
    · exact (top _ _ zero).trans (raise ((le_max_right A B).trans (le_max_right ..)))) (fun z a ↦ by
    dsimp only [T]
    split_ifs
    · simpa only [norm_zero] using mul_nonneg pos (Real.rpow_nonneg (zero_le_one.trans qo) (α+1))
    · have bound := regularPairTerm_norm_le ψ nt (by omega) geo.1 P frame (front z) (back z) a
      exact (bound.trans (Real.rpow_le_rpow_of_exponent_le qo pairWidth)).trans (by simpa only [one_mul] using (raise (x:=α+1) one))) (fun z a out ↦ by
    dsimp only [T]
    split_ifs with zero
    · simpa only [norm_zero] using mul_nonneg pos (Real.rpow_nonneg (zero_le_one.trans qo) α)
    · exact (off z a zero out).trans (raise ((le_max_left A B).trans (le_max_right ..))))
  have singular := (pole k ((le_max_right ..).trans_lt hU) P F ψ nt geo reg ranks model).1
  have both := fitsFifth_add (le_max_left 0 U) nnC (singular.monoConstant (le_max_right ..)) regular
  convert both using 2
  rename_i z
  rw [actual]
  by_cases zero : front (m:=m+2) (n:=m+2) z=0
  · simp only [zero,ite_true,add_zero]
  · simp only [zero,ite_false]
    exact splitRegularCentre ψ F P (front z) (back z)

theorem nonoppositeRows_seven (projection : Claim.projectScalarStrata) (poles : Claim.pencilRows)
    (exceptional : smallPairExceptional 7 1 (9/2)) (average : sevenRegularAverage) :
    RegularPencil.effectiveNonoppositeRows 7 :=
  smallNonoppositeRows projection poles (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    exceptional average

theorem nonoppositeRows_eight (projection : Claim.projectScalarStrata) (poles : Claim.pencilRows)
    (exceptional : smallPairExceptional 8 2 (11/2)) : RegularPencil.effectiveNonoppositeRows 8 := by
  apply smallNonoppositeRows projection poles (j:=2) (α:=11/2) (β:=6) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) exceptional
  refine ⟨1,3,zero_le_one,?_⟩
  intro k _ _ char P F ψ nt geo _ _ frame h w _
  have nz (i : ℕ) (lo : 0 < i) (hi : i ≤ 3) : (i:k) ≠ 0 := fun h ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k i).mp h))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  simpa only [Nat.cast_ofNat,show (8:ℝ)/2+2=6 by norm_num,one_mul] using
    regularCentre_norm_le ψ nt (by omega) geo.1 P frame h w

end DimensionGrowth.Pencil
