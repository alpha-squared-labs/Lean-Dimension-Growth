/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetTable
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantFullExtension
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow

/-! Assembly of the determinant frequency-coset rows. Only the local
finite and dense support estimate for level five is needed beyond
`Claim.formsOfDeterminant` and `Claim.matrixCorrelation`. -/

@[expose] public noncomputable section
open Matrix Module
open scoped Classical
namespace DimensionGrowth

def determinantCosetLevelFiveProfile (cut : ∀ (E : Type) [Field E], Mat E 3 → Mat E 3 → Prop) : Prop :=
  ∃ b D : ℕ, ∀ (k E : Type) [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    [NeZero (2:E)] [NeZero (3:E)] (F : Poly k 8) (U : Vec k 8 →ₗ[k] Mat E 3) (N : Mat E 3),
    matrixPresentation F U N → 2≤N.rank → finrank k E=1 ∨ finrank k E=2 →
    ∃ S T : Set (Vec (Alg k) (8+8)), complexity S b ∧ codimAtLeast S 2 ∧
      complexity T b ∧ codimAtLeast T 6 ∧ ∀ (z : Vec k (8+8)) (A : Mat E 3),
      front z≠(0 : Vec k 8) → (∀ x, algebraMap k E (dot (back z) x)=(A*U x).trace) →
      ((Finset.univ.filter (fun t : k ↦ cut E (U (front z)) (A+t • N))).card : ℝ)*
        residueSize k^5/residueSize k ≤
        (if extendVec (algebraMap k (Alg k)) z∈S then D*residueSize k^4 else 0)+
        (if extendVec (algebraMap k (Alg k)) z∈T then residueSize k^5 else 0)

abbrev determinantCosetLevelFiveInput : Prop :=
  determinantCosetLevelFiveProfile (fun _ _ H A ↦ detExceptional 5 H A)

theorem determinantCosets_of_levelFive (descent : Claim.formsOfDeterminant)
    (estimate : Claim.matrixCorrelation) (levelFive : determinantCosetLevelFiveInput) :
    Claim.determinantCosets := by
  obtain ⟨C,p,full⟩ := determinantCoset_geometricLineBound descent estimate
  obtain ⟨b₄,D₄,four⟩ := determinantCoset_levelFourRow
  obtain ⟨b₅,D₅,five⟩ := levelFive
  obtain ⟨b₆,six⟩ := determinantCoset_levelSixRow
  obtain ⟨b₇,seven⟩ := determinantCoset_topRow
  let M := max 0 C
  let W : ℝ := (D₄:ℝ)+D₅+8
  refine ⟨M*W,17+b₄+b₅+(b₅+b₆)+(34+b₇),max p 3,?_⟩
  intro k _ _ char F ψ hom nontriv sectionModel
  obtain ⟨E,field,finite,algebra,degree,U,N,rank,pres,lifts⟩ :=
    full k ((le_max_left ..).trans_lt char) F hom sectionModel
  let : Field E := field
  let : Fintype E := finite
  let : Algebra k E := algebra
  have high : 3<ringChar E := ((le_max_right ..).trans_lt char).trans_eq (Algebra.ringChar_eq k E)
  have nonzero (n : ℕ) (pos : 0<n) (cap : n≤3) : (n:E)≠0 := fun zero ↦
    (cap.trans_lt high).not_ge (Nat.le_of_dvd pos ((ringChar.spec E n).mp zero))
  let : NeZero (2:E) := ⟨by simpa using nonzero 2 (by decide) (by decide)⟩
  let : NeZero (3:E) := ⟨by simpa using nonzero 3 (by decide) (by decide)⟩
  have highRank : 2≤N.rank := by omega
  have nz : N≠0 := by rintro rfl; rw [rank_zero] at highRank; omega
  obtain ⟨P,cp,dp,weight₄⟩ := four k E F U N pres nz degree
  obtain ⟨Q,S₅,cq,dq,cs₅,ds₅,weight₅⟩ := five k E F U N pres highRank degree
  obtain ⟨S₆,T₆,cs₆,ds₆,ct₆,dt₆,weight₆⟩ := six k E F U N pres highRank degree
  obtain ⟨T₇,ct₇,dt₇,_,weight₇⟩ := seven k E F U N pres nz degree
  apply determinantCoset_tableOfBounds _ _ P Q (S₅∪S₆) (T₆∪T₇) cp dp cq dq
    (complexity_union_add cs₅ cs₆) (zeroCentre_codim_union ds₅ ds₆)
    (complexity_union_add ct₆ ct₇) (zeroCentre_codim_union dt₆ dt₇)
  intro z e three pFour pFive pSix pSeven
  let q := residueSize k
  have unit : 1≤q := Nat.one_le_cast.mpr Fintype.card_pos
  have qpos := zero_lt_one.trans_le unit
  have posM : 0≤M := le_max_left ..
  have posW : 0≤W := by dsimp [W]; positivity
  by_cases zero : front z=(0 : Vec k 8)
  · simp only [zero,ite_true,norm_zero]
    exact mul_nonneg (mul_nonneg posM posW) (pow_nonneg qpos.le _)
  simp only [zero,ite_false]
  obtain ⟨A,_,trace,atLift⟩ := lifts ψ nontriv (back z)
  let coeff (i : ℕ) : ℝ :=
    (Finset.univ.filter (fun t : k ↦ detExceptional i (U (front z)) (A+t • N))).card
  let cost (i : ℕ) := coeff i*q^i/q
  have pos (i : ℕ) : 0≤cost i := by dsimp [cost,coeff]; positivity
  have expanded : (∑ i ∈ Finset.Icc 4 7,coeff i*q^i)/q=cost 4+cost 5+cost 6+cost 7 := by
    rw [show Finset.Icc 4 7=({4,5,6,7}:Finset ℕ) by decide]
    simp [add_div,cost,add_assoc]
  have initial := atLift (front z) zero
  change ‖_‖≤C*(q^3+(∑ i ∈ Finset.Icc 4 7,coeff i*q^i)/q) at initial
  rw [expanded] at initial
  let w := extendVec (algebraMap k (Alg k)) z
  have indicator (a : ℝ) (ha : 0≤a) (i : ℕ) (S : Set (Vec (Alg k) (8+8))) (ord : w∈S → i≤e) :
      (if w∈S then a*q^i else 0)≤a*q^e := by
    by_cases hit : w∈S
    · simp only [hit,ite_true]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ unit (ord hit)) ha
    · simp only [hit,ite_false]
      exact mul_nonneg ha (pow_nonneg qpos.le _)
  have one (i : ℕ) (S : Set (Vec (Alg k) (8+8))) (ord : w∈S → i≤e) :
      (if w∈S then q^i else 0)≤q^e := by simpa only [one_mul] using indicator 1 zero_le_one i S ord
  have threePow := pow_le_pow_right₀ unit three
  have f4 : cost 4≤(D₄:ℝ)*q^e+q^e := (weight₄ z A trace).trans (add_le_add
    (mul_le_mul_of_nonneg_left threePow (Nat.cast_nonneg _)) (one 4 P pFour))
  have f5 : cost 5≤(D₅:ℝ)*q^e+q^e := (weight₅ z A zero trace).trans (add_le_add
    (indicator D₅ (Nat.cast_nonneg _) 4 Q pFive) (one 5 S₅ (fun h ↦ pSix (Or.inl h))))
  have f6 : cost 6≤3*q^e+q^e := (weight₆ z A zero trace).trans (add_le_add
    (indicator 3 (by norm_num) 5 S₆ (fun h ↦ pSix (Or.inr h))) (one 6 T₆ (fun h ↦ pSeven (Or.inl h))))
  have f7 : cost 7≤q^e := (weight₇ z A trace).trans (one 6 T₇ (fun h ↦ pSeven (Or.inr h)))
  have combined : q^3+(cost 4+cost 5+cost 6+cost 7)≤W*q^e := by
    apply (add_le_add threePow (add_le_add (add_le_add (add_le_add f4 f5) f6) f7)).trans_eq
    dsimp [W]
    ring
  calc
    _ ≤ C*(q^3+(cost 4+cost 5+cost 6+cost 7)) := initial
    _ ≤ M*(q^3+(cost 4+cost 5+cost 6+cost 7)) := mul_le_mul_of_nonneg_right (le_max_right ..)
      (add_nonneg (pow_nonneg qpos.le _) (add_nonneg (add_nonneg (add_nonneg (pos 4) (pos 5)) (pos 6)) (pos 7)))
    _ ≤ M*(W*q^e) := mul_le_mul_of_nonneg_left combined posM
    _ = _ := (mul_assoc ..).symm

end DimensionGrowth
