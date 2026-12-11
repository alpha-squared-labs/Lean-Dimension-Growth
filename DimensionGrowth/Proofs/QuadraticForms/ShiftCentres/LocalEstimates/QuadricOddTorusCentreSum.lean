/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricCentreTorusPhase
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.SignedTorusPolynomial
import all DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalOddPlane
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticSums

/-! The odd-rank Gauss character supplies a half-power saving on a normal
torus curve. The two affine endpoint omissions are both retained. -/

public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

theorem quadricOddTorus_centreSum (N : ℕ) :
    ∃ (A : ℝ) (p₀ : ℕ),0<A ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (F : Poly k (N+3)) (M : Mat k N),M.IsSymm → Odd M.rank →
      ∀ (B : Fin N → Poly k 3), (∀ i,(B i).IsHomogeneous 2) → ∀ (C : Poly k 3), C.IsHomogeneous 3 →
      (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun u ↦ eval u C) x t) →
      ∀ (σ : k),σ≠0 → ∀ (v : Vec k N) (l : Vec k 3) (u w : k) (T : Fin 3 → Poly k 2),
      (∀ i,(T i).totalDegree≤1) → T 0=X 0 →
      let t (y : k) : Vec k 3 := fun i ↦ eval ![y,y⁻¹] (T i)
      (∀ y,y≠0 → v+σ • quadricZeroCentreOutputs B (t y)∈M.mulVecLin.range) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 →
      ‖∑ y : k,if y≠0 ∧ (y+u≠0 ∧ y+w≠0) then quadricCentredRay F ψ σ v l (t y) else 0‖≤
        A*residueSize k^((N:ℝ)-M.rank/2+1/2) := by
  obtain ⟨A,p,ap,torus⟩ := RegularPencil.oddTorusPolynomialWeil 5
  refine ⟨A+2,max p 2,by linarith,?_⟩
  intro k _ _ char F M sym parity B bh C ch model σ ns v l u w T degree first t compatible ψ nt
  obtain ⟨P,deg,phase⟩ := quadricCentre_torus_presentation F M sym B bh C ch model σ ns v l T degree first
  let q := residueSize k
  let α := (N:ℝ)-M.rank/2
  let χ := (quadraticChar k).ringHomComp (Int.castRingHom ℂ)
  let G := ∑ x : Vec k N,ψ (quad M x)
  let f (y : k) := χ y*ψ (eval ![y,y⁻¹] P)
  have odd : ringChar k≠2 := by omega
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have one : 1≤q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos
  have power (y : k) : χ y ^ M.rank=χ y := by
    change (quadraticChar k y:ℂ)^M.rank=(quadraticChar k y:ℂ)
    rcases quadraticChar_isQuadratic k y with h|h|h
    · rw [h,Int.cast_zero,zero_pow parity.pos.ne']
    · simp [h]
    · simp only [h,Int.cast_neg,Int.cast_one];exact parity.neg_one_pow
  have unit : ‖χ σ‖=1 := by
    rcases quadraticChar_isQuadratic k σ with h|h|h
    all_goals change ‖(quadraticChar k σ:ℂ)‖=1
    all_goals first | exact (ns (quadraticChar_eq_zero_iff.mp h)).elim | rw [h];norm_num
  have normG : ‖G‖=q^α := by
    have eq := (quadratic_rank_radical ψ nt odd M sym 0).1 (fun _ _ ↦ by simp [dot])
    simpa [G,q,α,phaseSum,dot] using eq
  have amp (y : k) : ‖f y‖≤1 := by
    rw [show f y=χ y*ψ (eval ![y,y⁻¹] P) from rfl,norm_mul,AddChar.norm_apply,mul_one]
    change ‖(quadraticChar k y:ℂ)‖≤1
    rcases quadraticChar_isQuadratic k y with h|h|h <;> rw [h] <;> norm_num
  let e : Vec k 2 := Pi.single 0 1
  let u' : Vec k 2 := Pi.single 0 u
  let w' : Vec k 2 := Pi.single 0 w
  have full : ‖∑ y : k,f y‖≤A*Real.sqrt q := torus k ((le_max_left ..).trans_lt char) ψ nt P deg
  have cut := MovingRadical.maskedScale (isHomogeneous_X k (0:Fin 2)) e u' w' f
    (A*Real.sqrt q) 1 zero_le_one amp full (mul_nonneg ap.le (Real.sqrt_nonneg _))
  have point (y : k) :
      (if y≠0 ∧ (y+u≠0 ∧ y+w≠0) then quadricCentredRay F ψ σ v l (t y) else 0)=
        (χ σ*G)*(if eval (y • e+u') (X 0)≠0 ∧ eval (y • e+w') (X 0)≠0 then f y else 0) := by
    have cuts : (eval (y • e+u') (X 0)≠0 ∧ eval (y • e+w') (X 0)≠0) ↔ y+u≠0 ∧ y+w≠0 := by
      simp [e,u',w']
    simp only [cuts]
    by_cases ny : y=0
    · simp [ny,f,χ]
    by_cases mask : y+u≠0 ∧ y+w≠0
    · rw [ite_eq_left ⟨ny,mask⟩,ite_eq_left mask,phase ψ nt odd y ny (compatible y ny)]
      change ψ _*(χ (σ*y)^M.rank*G)=_
      rw [power,map_mul]
      dsimp only [f]
      ring
    · rw [ite_eq_right (fun live ↦ mask live.2),ite_eq_right mask,mul_zero]
  simp_rw [point]
  rw [←mul_sum,norm_mul,norm_mul,unit,one_mul,normG]
  apply (mul_le_mul_of_nonneg_left cut (Real.rpow_nonneg qp.le _)).trans
  have s : 1≤Real.sqrt q := Real.one_le_sqrt.mpr one
  simp only [Nat.cast_one,mul_one]
  calc
    q^α*(A*Real.sqrt q+2) ≤ q^α*((A+2)*Real.sqrt q) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (Real.rpow_nonneg qp.le _)
    _ = (A+2)*q^(α+1/2) := by rw [Real.rpow_add qp,←Real.sqrt_eq_rpow]; ring

end DimensionGrowth
