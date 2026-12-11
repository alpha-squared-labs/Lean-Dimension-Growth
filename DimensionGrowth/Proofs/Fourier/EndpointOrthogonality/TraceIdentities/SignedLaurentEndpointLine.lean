/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.SignedTorusPolynomial
import all DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalOddPlane

/-! An odd character on a Laurent line with both original endpoint masks. -/
public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

theorem signedLaurent_endpointLine (D : ℕ) : ∃ (A : ℝ) (p : ℕ),0 < A ∧
    ∀ (k : Type) [Field k] [Fintype k],p < ringChar k → ∀ (ψ : AddChar k ℂ),ψ≠1 →
    ∀ (P : Poly k 4),P.totalDegree≤D → ∀ (s a b c u d : k),
    ‖∑ y : k,if y≠0 ∧ (y+u≠0 ∧ y+d≠0) then
      (quadraticChar k y:ℂ)*ψ (eval ![y,s*y,a*y+b*y⁻¹+c,y⁻¹] P) else 0‖≤A*Real.sqrt (residueSize k) := by
  obtain ⟨A,p,ap,torus⟩ := RegularPencil.oddTorusPolynomialWeil D
  refine ⟨A+2,p,by linarith,?_⟩
  intro k _ _ char ψ nt P deg s a b c u d
  let T : Fin 4 → Poly k 2 := ![X 0,C s*X 0,C a*X 0+C b*X 1+C c,X 1]
  have term (x : k) (i : Fin 2) : (C x*X i : Poly k 2).totalDegree≤1 :=
    (totalDegree_mul ..).trans (by simp)
  have line (i : Fin 4) : (T i).totalDegree≤1 := by
    fin_cases i
    · simp [T]
    · exact term s 0
    · exact (totalDegree_add ..).trans (max_le ((totalDegree_add ..).trans (max_le (term a 0) (term b 1))) (by simp))
    · simp [T]
  let R := aeval T P
  have dr : R.totalDegree≤D := by
    have bound := totalDegree_eval₂_C_comp_le (D:=1) P (RingHom.id k) (f:=T) (fun i _ ↦ line i)
    change (eval₂ C T P).totalDegree≤D
    exact (by simpa using bound : (eval₂ C T P).totalDegree≤P.totalDegree).trans deg
  let f (y : k) := (quadraticChar k y:ℂ)*ψ (eval ![y,y⁻¹] R)
  have ev (y : k) : eval ![y,y⁻¹] R=eval ![y,s*y,a*y+b*y⁻¹+c,y⁻¹] P := by
    change aeval ![y,y⁻¹] (aeval T P)=_
    rw [comp_aeval_apply]
    have eq : (fun i ↦ aeval ![y,y⁻¹] (T i))=![y,s*y,a*y+b*y⁻¹+c,y⁻¹] := by
      funext i;fin_cases i <;> simp [T]
    rw [eq];rfl
  have amp (y : k) : ‖f y‖≤1 := by
    change ‖(quadraticChar k y:ℂ)*ψ _‖≤1
    rw [norm_mul,AddChar.norm_apply,mul_one]
    rcases quadraticChar_isQuadratic k y with h|h|h <;> rw [h] <;> norm_num
  let e : Vec k 2 := Pi.single 0 1
  let u' : Vec k 2 := Pi.single 0 u
  let d' : Vec k 2 := Pi.single 0 d
  have cut := MovingRadical.maskedScale (isHomogeneous_X k (0:Fin 2)) e u' d' f _ 1 zero_le_one amp
    (torus k char ψ nt R dr) (mul_nonneg ap.le (Real.sqrt_nonneg _))
  have point (y : k) :
      (if eval (y • e+u') (X 0)≠0 ∧ eval (y • e+d') (X 0)≠0 then f y else 0)=
      (if y≠0 ∧ (y+u≠0 ∧ y+d≠0) then (quadraticChar k y:ℂ)*ψ (eval ![y,s*y,a*y+b*y⁻¹+c,y⁻¹] P) else 0) := by
    by_cases ny : y=0
    · simp [ny,f]
    · simp [e,u',d',f,ny,ev]
  simp_rw [point] at cut
  have one : 1≤Real.sqrt (residueSize k) := Real.one_le_sqrt.mpr (by dsimp [residueSize];exact_mod_cast Fintype.card_pos (α:=k))
  exact cut.trans (by push_cast; nlinarith)

end DimensionGrowth
