/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ConicSamples
import Mathlib.Tactic

/-! The fourth power of the height of a conic plane is bounded by
a constant times the cube of the height of the normalized Chow form. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial Height
namespace DimensionGrowth.SharpConic

variable {K : Type} [Field K] [NumberField K]

def plane (y : Vec K 4) := LinearMap.ker (dotProductEquiv K _ y)

theorem dimension {y : Vec K 4} (ny : y ≠ 0) : finrank K (plane y) = 3 := by
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero
    (show dotProductEquiv K _ y ≠ 0 from (dotProductEquiv K _).map_ne_zero_iff.mpr ny)
  rw [finrank_fin_fun] at dim
  unfold plane
  omega

theorem nonsingular {y : Vec K 4} (ny : y ≠ 0) (Q : Poly K 4)
    (smooth : ∀ z : Vec (Alg K) 4, dot (algebraMap K (Alg K) ∘ y) z = 0 →
      eval z (geometric Q) = 0 → z ≠ 0 →
      LinearIndependent (Alg K) ![algebraMap K (Alg K) ∘ y,gradientAt (geometric Q) z])
    (A : Mat K 4) (grad : ∀ i, pderiv i Q = linForm (A i))
    (diag : ∀ x, x ⬝ᵥ A *ᵥ x = 2*eval x Q) : restrictedMatrixRadical A (plane y) = ⊥ := by
  let ι := algebraMap K (Alg K)
  have an : K ∙ y = coordinateAnnihilator (plane y) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        ((mem_coordinateAnnihilator _ _).mpr fun _ h ↦ h))
    · rw [finrank_span_singleton ny]
      have hr := coordinateAnnihilator_rank (plane y)
      have hd := dimension ny
      rw [hd] at hr
      exact Nat.add_left_cancel (show 3 + 1 = 3 + _ from hr.symm)
  apply bot_unique
  intro x hx
  obtain ⟨mem,ortho⟩ := (mem_restrictedMatrixRadical _ _ _).mp hx
  have zero : dot y x = 0 := mem
  have m : A *ᵥ x ∈ K ∙ y := by
    rw [an,mem_coordinateAnnihilator]
    intro z hz
    rw [dotProduct_comm]
    exact ortho z hz
  obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp m
  have van : eval x Q = 0 := by
    have h := (diag x).symm.trans (ortho x mem)
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  refine (Submodule.mem_bot K).mpr ?_
  by_contra nz
  have h1 : dot (ι ∘ y) (ι ∘ x) = 0 := by
    simpa [dot] using congrArg ι zero
  have h2 : eval (ι ∘ x) (geometric Q) = 0 := by
    have e : eval₂Hom (RingHom.id K) x Q = 0 := van
    have lifted := congrArg ι e
    rw [map_eval₂Hom,RingHom.comp_id,map_zero] at lifted
    rw [geometric,eval_map]
    exact lifted
  have ne : ι ∘ x ≠ 0 := fun h ↦ nz (funext fun i ↦ ι.injective ((congrFun h i).trans ι.map_zero.symm))
  have li := smooth _ h1 h2 ne
  have bad : ι c • (ι ∘ y) = gradientAt (geometric Q) (ι ∘ x) := by
    ext i
    change ι c * ι (y i) = eval (ι ∘ x) (pderiv i (MvPolynomial.map ι Q))
    have e : c * y i = (A *ᵥ x) i := congrFun eq i
    rw [pderiv_map,grad,← map_mul,e]
    simp [linForm,Matrix.mulVec,dotProduct]
  have fail := Fintype.linearIndependent_iff.mp li ![-ι c,1] (by
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,one_smul,neg_smul]
    rw [← bad,neg_add_cancel]) 1
  exact one_ne_zero fail

theorem bound (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1:ℝ), ∀ {y : Vec K 4} {Q : Poly K 4} {Ψ : Poly K 6},
      y ≠ 0 → Q.IsHomogeneous 2 → Ψ.IsHomogeneous 2 → represents y Q Ψ →
      (∀ z : Vec (Alg K) 4, dot (algebraMap K (Alg K) ∘ y) z = 0 →
       eval z (geometric Q) = 0 → z ≠ 0 →
       LinearIndependent (Alg K) ![algebraMap K (Alg K) ∘ y,gradientAt (geometric Q) z]) →
      mulHeight y ^ 4 ≤ C * coeffHeight Ψ ^ 3 := by
  obtain ⟨a,ha,upper⟩ := price K
  let b := ((1+(1+3)).factorial:ℝ)^finrank ℚ K
  have hb : 1 ≤ b := one_le_pow₀ (by norm_num)
  refine ⟨b*a^3,one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ ha),?_⟩
  intro y Q Ψ ny hom hΨ val smooth
  obtain ⟨A,sym,grad,diag⟩ := quadric_gradient hom
  let W : Matrix (Fin 1) (Fin 4) K := Matrix.of fun _ ↦ y
  have li : LinearIndependent K W.row := linearIndependent_unique_iff.mpr ny
  have onto : Function.Surjective W.mulVec := by
    obtain ⟨i,hi⟩ : ∃ i, y i ≠ 0 := by by_contra! h; exact ny (funext h)
    intro x
    refine ⟨Pi.single i (x 0 / y i),?_⟩
    ext j
    fin_cases j
    simp [W,Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite]
    field_simp
  have ker : W.mulVecLin.ker = plane y := by
    ext x
    change (fun _ : Fin 1 ↦ y ⬝ᵥ x) = 0 ↔ y ⬝ᵥ x = 0
    exact ⟨fun e ↦ congrFun e 0,fun e ↦ funext (fun _ ↦ e)⟩
  have nz : (fun i ↦ y i ^ 2) ≠ 0 := fun h ↦ ny (funext fun i ↦
    (eq_zero_of_pow_eq_zero (show y i ^ 2 = 0 from congrFun h i)))
  have rad := nonsingular ny Q smooth A grad diag
  have h := restrictedPencil_sampleHeight W onto A sym _ nz (samples Ψ)
    (fun i x z hx hz ↦ onPlane val A sym diag i x z (congrFun hx 0) (congrFun hz 0))
    (by decide : 0 < 3) (by rw [ker,rad,finrank_bot,dimension ny])
  rw [ker,rad,show (fun i ↦ y i ^ 2) = y ^ 2 from rfl,mulHeight_pow] at h
  have p := mulHeight_pos y
  have c := upper Ψ hΨ
  have w := hyperplane_height_le_givenNormal (plane y) y ny rfl
  have j : 1 ≤ planeHeight (⊥ : Submodule K (Vec K 4)) := one_le_mulHeight _
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos p)).mp
  calc
    _ = (mulHeight y ^ 2)^3 := by ring
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ j : 1 ≤ planeHeight (⊥ : Submodule K (Vec K 4))^2)
    _ ≤ _ := h
    _ ≤ b * mulHeight y^2 * (a * coeffHeight Ψ)^3 := by
      have h0 : 0 < planeHeight (plane y) := mulHeight_pos _
      have h3 := mulHeight_pos (fun t : Fin 4 × Fin 4 × Fin 4 ↦ samples Ψ t.1 t.2.1 t.2.2)
      change b * _ * _ ≤ _
      gcongr
    _ = _ := by ring

end DimensionGrowth.SharpConic
