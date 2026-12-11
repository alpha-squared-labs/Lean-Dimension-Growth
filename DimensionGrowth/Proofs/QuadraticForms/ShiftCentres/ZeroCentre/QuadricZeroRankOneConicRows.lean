/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroRankOneScalars
public import DimensionGrowth.Statements.Analytic

/-! Ordinary and exceptional estimates for the original normalized
nonzero-output, fixed-scalar row at binary output rank one. -/

public noncomputable section
open MvPolynomial Module Matrix
open scoped Classical
namespace DimensionGrowth

private theorem conicRowSize (N q d t : ℕ) (pos : 1≤N) (hq : 0<q) (hd : d≤q+1) (ht : t≤d)
    (row ζ : ℂ) (unit : ‖ζ‖=1)
    (rest : ‖row-((q:ℂ)^N/(q:ℂ)^2)*((t:ℂ)*((q:ℂ)*ζ))‖ ≤
      ((q:ℝ)^N/(q:ℝ)^2)*((d:ℝ)*(2*Real.sqrt q+2))) :
    ‖row‖ ≤ 10*(q:ℝ)^N ∧ (t≤3 → ‖row‖ ≤ 11*(q:ℝ)^(N-1)*Real.sqrt q) := by
  let scale := (q:ℝ)^N/(q:ℝ)^2
  have qp : 0<(q:ℝ) := by exact_mod_cast hq
  have q₁ : 1≤(q:ℝ) := by exact_mod_cast hq
  have sq₁ := Real.one_le_sqrt.mpr q₁
  have sqQ := Real.sqrt_le_self_iff.mpr (Or.inr q₁)
  have ns : 0≤scale := by dsimp [scale]; positivity
  let main := ((q:ℂ)^N/(q:ℂ)^2)*((t:ℂ)*((q:ℂ)*ζ))
  have mag : ‖main‖=scale*((t:ℝ)*q) := by simp only [main,scale,norm_mul,norm_div,norm_pow,Complex.norm_natCast,unit,mul_one]
  have cap : ‖row‖ ≤ scale*((d:ℝ)*(2*Real.sqrt q+2)+(t:ℝ)*q) := by
    calc
      ‖row‖ = ‖(row-main)+main‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le ..
      _ ≤ scale*((d:ℝ)*(2*Real.sqrt q+2))+scale*((t:ℝ)*q) := add_le_add rest mag.le
      _ = _ := (mul_add ..).symm
  have D : (d:ℝ)≤2*q := by
    have h : (d:ℝ)≤q+1 := by exact_mod_cast hd
    linarith
  have amp : 0≤2*Real.sqrt q+2 := by positivity
  have error : (d:ℝ)*(2*Real.sqrt q+2) ≤ 8*q*Real.sqrt q := calc
    _ ≤ (2*q)*(4*Real.sqrt q) := mul_le_mul D (by linarith) amp (by positivity)
    _ = _ := by ring
  have total : scale*(q:ℝ)^2=(q:ℝ)^N := div_mul_cancel₀ _ (pow_ne_zero 2 qp.ne')
  constructor
  · have T : (t:ℝ)≤2*q := (show (t:ℝ) ≤ d by exact_mod_cast ht).trans D
    have ordinary := error.trans (mul_le_mul_of_nonneg_left sqQ (show 0≤8*(q:ℝ) by positivity))
    calc
      _ ≤ _ := cap
      _ ≤ scale*(10*(q:ℝ)^2) := mul_le_mul_of_nonneg_left
        ((add_le_add ordinary (mul_le_mul_of_nonneg_right T qp.le)).trans_eq (by ring)) ns
      _ = _ := by linear_combination 10*total
  · intro few
    have T : (t:ℝ)≤3 := by exact_mod_cast few
    have small := (mul_le_mul_of_nonneg_right T qp.le).trans
      (le_mul_of_one_le_right (show 0≤3*(q:ℝ) by positivity) sq₁)
    have lower : scale*(q:ℝ)=(q:ℝ)^(N-1) := by
      dsimp only [scale]
      rw [show (q:ℝ)^N=(q:ℝ)^(N-1)*q from by rw [←pow_succ,Nat.sub_add_cancel pos]]
      field_simp
    calc
      _ ≤ _ := cap
      _ ≤ scale*(11*q*Real.sqrt q) := mul_le_mul_of_nonneg_left ((add_le_add error small).trans_eq (by ring)) ns
      _ = _ := by linear_combination 11*Real.sqrt q*lower

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] {N : ℕ}

/-- The scalar sum estimates give the normalized nonzero Kloosterman bound. At binary rank one the
ordinary amplitude is 11 q^(N−1)√q and the exceptional amplitude is 10 q^N, on the true
two-endpoint mask. -/
theorem quadricZeroCentre_rankOne_fixedU_rows (gauss : Claim.quadraticAndScalarSums) (pos : 1≤N)
    (F : Poly k (N+3)) (cubic : F.IsHomogeneous 3) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2)
    (rank : finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B)))=1)
    (C : Vec k 3 → k) (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) :
    let Q := quadricZeroCentreRestriction B
    ∃ (j : Fin N) (w₀ : Vec k N), Q j≠0 ∧ w₀ j=1 ∧ (∀ i, Q i=w₀ i • Q j) ∧
      ∀ (d v : Vec k N) (p l : Vec k 3), p 0≠0 → ∀ (ψ : AddChar k ℂ), ψ≠1 →
      ∀ u : k, u≠0 →
      let V := v+u • quadricZeroCentreShift M B d p
      let μ := -(V j)/u
      let h := Fin.append d p
      let w := Fin.append v l
      let row := quadricZeroCentreFixedUSum M B C d v p l ψ u
        (quadricZeroCentreEndpointMask {t : Vec k 3 | t 0≠0} p)
      (V≠V j • w₀ → row=0) ∧ (V=V j • w₀ → V≠0 →
        ‖row‖ ≤ 10*(Fintype.card k:ℝ)^N ∧
          (¬quadricConicExceptional F (Q j) h w u μ →
            ‖row‖ ≤ 11*(Fintype.card k:ℝ)^(N-1)*Real.sqrt (residueSize k))) := by
  intro Q
  obtain ⟨j,w₀,nj,wj,repr,all⟩ := quadricZeroCentre_rankOne_fixedU_conic_bound F cubic M sym B hom rank C model
  refine ⟨j,w₀,nj,wj,repr,?_⟩
  intro d v p l hp ψ hψ u hu V μ h w row
  have hchar : ringChar k≠2 := fun eq ↦ NeZero.ne (2:k)
    (by simpa using (ringChar.spec k 2).2 (by rw [eq]))
  have hK (z : k) (_hz : z≠0) : ‖kloostermanSum ψ 1 z‖ ≤ 2*Real.sqrt (residueSize k) := by
    simpa only [kloostermanSum,pow_zero,one_mul] using
      ((gauss k ψ hψ hchar).2 1 z 0).1 (Or.inl one_ne_zero)
  obtain ⟨off,on⟩ := all d v p l hp ψ hψ hchar hK u hu
  refine ⟨off,?_⟩
  intro hit nz
  let S := quadricConicTopDirections F (Q j) h w u μ
  have small := conicRowSize N (Fintype.card k) (quadricConicDirections (Q j)).card S.card pos
    Fintype.card_pos (quadricConic_directions_card _) (Finset.card_filter_le ..)
    row (ψ (u*eval h F)) (AddChar.norm_apply ..) (on hit nz)
  refine ⟨small.1,fun ordinary ↦ small.2 ?_⟩
  exact quadricConic_topDirections_card cubic (homogeneous_linearPullback _ (hom j)) h w u μ
    (not_and_or.mp ordinary)

end DimensionGrowth
