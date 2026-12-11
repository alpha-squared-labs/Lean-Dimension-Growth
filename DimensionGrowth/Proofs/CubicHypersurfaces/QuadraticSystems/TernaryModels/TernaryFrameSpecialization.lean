/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernarySectionOpen
public import DimensionGrowth.Proofs.Algebra.Polynomials.PowerSubstitution
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Two bounded constant columns and a moving column on the power curve.
A nonzero value on the last column prevents all affine base points. The
geometric certificate excludes only a bounded number of integer nodes. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def firstColumnSlice (P : Poly k (3*n)) (w x : Vec k n) : Poly k n :=
  aeval (ternaryFrameEntries ![X,C ∘ w,C ∘ x]) P

theorem firstColumnSlice_eval (P : Poly k (3*n)) (v w x : Vec k n) :
    eval v (firstColumnSlice P w x) = eval (ternaryFrameEntries ![v,w,x]) P := by
  change aeval (R := k) v (aeval _ P) = _
  rw [comp_aeval_apply,MvPolynomial.aeval_eq_eval]
  congr 2
  funext p
  dsimp only [ternaryFrameEntries]
  generalize (finProdFinEquiv.symm p).1 = i
  fin_cases i <;> simp

theorem firstColumnSlice_degree (P : Poly k (3*n)) (w x : Vec k n) :
    (firstColumnSlice P w x).totalDegree ≤ P.totalDegree := by
  apply (totalDegree_aeval_le (D := 1) P ?_).trans_eq (mul_one _)
  intro p _
  dsimp only [ternaryFrameEntries]
  generalize (finProdFinEquiv.symm p).1 = i
  fin_cases i <;> simp

abbrev TernarySeeds (n D : ℕ) := Fin (3*n) → Fin (D+3+1)

def seedColumns {R : Type*} [NatCast R] {D : ℕ} (z : TernarySeeds n D) (j : Fin 3) (i : Fin n) : R :=
  ((z (finProdFinEquiv (j,i))).val : R)

def powerFrame {R : Type*} [CommRing R] (b : ℕ) (t : R) (w x : Vec R n) : Fin 3 → Vec R n :=
  ![fun i ↦ t ^ b^i.val,w,x]

def integralPowerFrame {D : ℕ} (b : ℕ) (z : TernarySeeds n D) (t : ℤ) : Fin 3 → Vec ℤ n :=
  powerFrame b t (seedColumns z 1) (seedColumns z 2)

theorem integralPowerFrame_cast {D : ℕ} (b : ℕ) (z : TernarySeeds n D) (t : ℤ) :
    (fun j i ↦ (integralPowerFrame b z t j i : k)) =
      powerFrame b (t:k) (seedColumns z 1) (seedColumns z 2) := by
  funext j i; fin_cases j <;> simp [integralPowerFrame,powerFrame,seedColumns]

theorem ternaryFrame_specialization [CharZero k] {D : ℕ} (F : Poly k n) (nf : F ≠ 0)
    (degree : F.totalDegree ≤ 3) (P : Poly k (3*n)) (np : P ≠ 0) (dP : P.totalDegree ≤ D)
    (T : Finset ℤ) :
    ∃ (z : TernarySeeds n D) (bad : Finset ℤ), eval (seedColumns z 2) F ≠ 0 ∧
      bad.card ≤ D*(D+4)^n ∧ ∀ t ∈ T, t ∉ bad →
        eval (ternaryFrameEntries (fun j i ↦ (integralPowerFrame (D+4) z t j i : k))) P ≠ 0 := by
  let idx (i : Fin n) := finProdFinEquiv ((2:Fin 3),i)
  have injective : Function.Injective idx := fun _ _ h ↦ congrArg Prod.snd (finProdFinEquiv.injective h)
  have nz : rename idx F ≠ 0 := (map_ne_zero_iff _ (rename_injective _ injective)).mpr nf
  obtain ⟨z,hit⟩ := boundedPolynomialValue (P*rename idx F) (mul_ne_zero np nz)
    ((totalDegree_mul ..).trans (Nat.add_le_add dP ((totalDegree_rename_le ..).trans degree)))
  let A := seedColumns (R := k) z
  have data : ternaryFrameEntries A = fun i ↦ ((z i).val:k) := funext fun i ↦ by
    change ((z (finProdFinEquiv (finProdFinEquiv.symm i))).val : k) = _
    rw [Equiv.apply_symm_apply]
  rw [map_mul,eval_rename,← data] at hit
  have last : eval (A 2) F ≠ 0 := by
    simpa [idx,ternaryFrameEntries,Function.comp_def] using right_ne_zero_of_mul hit
  let Q := firstColumnSlice P (A 1) (A 2)
  have original : ![A 0,A 1,A 2] = A := funext fun i ↦ by fin_cases i <;> rfl
  have qnz : Q ≠ 0 := by
    intro zero
    have ev := firstColumnSlice_eval P (A 0) (A 1) (A 2)
    change eval (A 0) Q = _ at ev
    rw [zero,map_zero,original] at ev
    exact left_ne_zero_of_mul hit ev.symm
  have dq : Q.totalDegree ≤ D := (firstColumnSlice_degree ..).trans dP
  let b := D+4
  obtain ⟨bad,card,good⟩ := polynomialExceptionalNodes (powerSubstitution b Q)
    (powerSubstitution_ne_zero Q (by dsimp [b]; omega) qnz) T
  refine ⟨z,bad,last,card.trans ((powerSubstitution_degree (by dsimp [b]; omega : 1 ≤ b) Q).trans
    (Nat.mul_le_mul_right _ dq)),?_⟩
  intro t ht outside
  have chosen := good t ht outside
  rw [powerSubstitution_eval,show Q = firstColumnSlice P (A 1) (A 2) from rfl,firstColumnSlice_eval] at chosen
  rw [integralPowerFrame_cast]
  exact chosen

end DimensionGrowth
