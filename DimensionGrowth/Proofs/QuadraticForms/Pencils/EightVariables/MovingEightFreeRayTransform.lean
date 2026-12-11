/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightFreeRayGauss
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import Mathlib.Tactic

/-! Exact fixed-scalar transform on a free-scale ray. The two normal
polynomials are pulled back along the actual transverse displacement. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingEightFreeRay
open MovingEightSingularDirection MovingEightPair
variable {k : Type} [Field k]

def frame (h : Vec k 8) : Vec k 2 →ₗ[k] Vec k 2 := (of ![![1,h 3],![0,h 4]]).mulVecLin

private theorem frame_val (h : Vec k 8) (s a : k) :
    frame h ![s,a] = ![s+a*h 3,a*h 4] := by
  funext i; fin_cases i <;> simp [frame,mulVec,dotProduct,Fin.sum_univ_two,mul_comm]

def normForm (h : Vec k 8) (H : Poly k 2) := linearPullback (frame h) H

def detForm (h : Vec k 8) (P : Pencil k 2) := linearPullback (frame h) (pencilPolynomial P).det

theorem detHom (h : Vec k 8) (P : Pencil k 2) : (detForm h P).IsHomogeneous 2 := by
  apply homogeneous_linearPullback
  have ent (i j : Fin 2) : ((pencilPolynomial P) i j).IsHomogeneous 1 := by
    change (X 0*C (P.M₀ i j)+X 1*C (P.M₁ i j) : Poly k 2).IsHomogeneous 1
    simpa [mul_comm] using ((isHomogeneous_X k (0 : Fin 2)).C_mul (P.M₀ i j)).add
      ((isHomogeneous_X k (1 : Fin 2)).C_mul (P.M₁ i j))
  rw [det_fin_two]
  exact ((ent 0 0).mul (ent 1 1)).sub ((ent 0 1).mul (ent 1 0))

theorem endpoint_iff (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (h l : Vec k 8) (u r s : k)
    (nz : u/(r*(1-r))*s ≠ 0) :
    endpoints P H h r s (longitudinal P b H h l u r s) ↔
      movingEightRayEndpoints (normForm h H) (detForm h P) u (eval ![1,0] (b 0)) (parallel P b H h l u) (h 5) r s := by
  rw [longitudinal_eq P b H h l u r s nz]
  simp only [movingEightRayEndpoints,endpoints,map_mul,normForm,detForm,eval_linearPullback,frame_val,
    RingHom.map_det,Pencil.eval_matrix,mul_ne_zero_iff,neg_mul,sub_eq_add_neg]
  tauto

variable [Fintype k]

/-- The contribution of one original scalar U after solving the longitudinal
equation; it retains both original endpoints and the binary Gauss sum. -/
def fixed (ψ : AddChar k ℂ) (rad : Bool) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2)
    (H : Poly k 2) (h l : Vec k 8) (u : k) : ℂ :=
  (Fintype.card k:ℂ) * ∑ r : k, ∑ s ∈ scales (project rad l) (displacement rad P b H h) (ray rad P b H) u r,
    let y := longitudinal P b H h l u r s
    if endpoints P H h r s y then ψ (scalarPhase F P h l u r s y)*binaryTerm ψ P b H h l u r s else 0

theorem ray_eq_sum [NeZero (2:k)] [NeZero (3:k)] {F : Poly k 8} (hom : F.IsHomogeneous 3)
    (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2) (hb : ∀ i,(b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2)
    (model : ∀ a y, eval (Fin.append a y) F=dot a (output b H y)+remainder P y)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) (rad : Bool)
    (row : rad = true → ∀ j, P.M₀ 1 j=0) (h l : Vec k 8) :
    raySlicedSum ψ F P b H h l = ∑ u : k, fixed ψ rad F P b H h l u := by
  rw [raySlicedSum_eq hom P b H hb hH model,slice_eq ψ nt odd rad F P b H row,contribution,mul_sum]
  rfl

def scalarSum (ψ : AddChar k ℂ) (J : Mat k 2) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2)
    (H : Poly k 2) (h l : Vec k 8) (u : k) : ℂ :=
  let c := coefficients J F P b H h l u
  movingEightScalePairSum ψ u (c 0) (c 1) (c 2) (c 3) (fun v ↦ (quadraticChar k v:ℂ)^P.M₀.rank)
    (movingEightRayEndpoints (normForm h H) (detForm h P) u (eval ![1,0] (b 0)) (parallel P b H h l u) (h 5))

theorem fixed_eq (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) (rad : Bool)
    (J : Mat k 2) (sym : J.IsSymm) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (h l : Vec k 8) (u : k) (nu : u ≠ 0) (free : ray rad P b H=0)
    (compatible : project rad l+u • displacement rad P b H h=0)
    (scalarLift : P.M₀ *ᵥ (J *ᵥ linearTwist P b H h l u) = linearTwist P b H h l u)
    (pencilLift : P.M₀ *ᵥ (J *ᵥ pencilTwist P) = pencilTwist P) :
    fixed ψ rad F P b H h l u = (Fintype.card k:ℂ)*(ψ (u*eval h F)*gauss ψ P)*scalarSum ψ J F P b H h l u := by
  classical
  rw [fixed,scalarSum,movingEightScalePairSum,mul_assoc]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl; intro r _
  rw [scales,sum_filter,mul_sum]
  apply sum_congr rfl; intro s _
  simp only [free,smul_zero,add_zero,compatible,and_true]
  by_cases hr : r ≠ 0 ∧ r ≠ 1 ∧ s ≠ 0
  swap
  · simp [hr,←and_assoc]
  have nz := mul_ne_zero (div_ne_zero nu (mul_ne_zero hr.1 (sub_ne_zero.mpr hr.2.1.symm))) hr.2.2
  rw [ite_eq_left (And.intro nu hr)]
  have masks := endpoint_iff P b H h l u r s nz
  by_cases mask : endpoints P H h r s (longitudinal P b H h l u r s)
  · rw [ite_eq_left mask,ite_eq_left ⟨hr.1,hr.2.1,hr.2.2,masks.mp mask⟩]
    exact complete ψ nt odd J sym F P b H h l u r s nz scalarLift pencilLift
  · rw [ite_eq_right mask,ite_eq_right (fun a ↦ mask (masks.mpr a.2.2.2)),mul_zero]

theorem fixed_off (ψ : AddChar k ℂ) (rad : Bool) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2)
    (H : Poly k 2) (h l : Vec k 8) (u : k) (free : ray rad P b H=0)
    (off : u=0 ∨ project rad l+u • displacement rad P b H h ≠ 0) : fixed ψ rad F P b H h l u=0 := by
  rcases off with rfl|bad
  · simp [fixed,scales]
  · simp [fixed,scales,free,bad]

theorem gauss_norm (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) (P : Pencil k 2) :
    ‖gauss ψ P‖ = residueSize k^(2-(P.M₀.rank:ℝ)/2) := by
  have sum := (quadratic_rank_radical ψ nt odd P.M₀ P.sym₀ 0).1 (fun _ _ ↦ by simp [dot])
  simpa [gauss,phaseSum,dot] using sum

/-- For each compatible scalar, any nonzero phase coefficient or odd
binary rank saves a square root on the actual two-mask ray. -/
theorem fixed_bound (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) (rad : Bool)
    (J : Mat k 2) (sym : J.IsSymm) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hH : H.IsHomogeneous 2) (h l : Vec k 8) (u : k) (nu : u ≠ 0) (free : ray rad P b H=0)
    (compatible : project rad l+u • displacement rad P b H h=0)
    (scalarLift : P.M₀ *ᵥ (J *ᵥ linearTwist P b H h l u) = linearTwist P b H h l u)
    (pencilLift : P.M₀ *ᵥ (J *ᵥ pencilTwist P) = pencilTwist P)
    (active : (∃ i, coefficients J F P b H h l u i ≠ 0) ∨ Odd P.M₀.rank) :
    ‖fixed ψ rad F P b H h l u‖ ≤ residueSize k*residueSize k^(2-(P.M₀.rank:ℝ)/2)*
      (residueSize k*(14+3*Real.sqrt (residueSize k))) := by
  rw [fixed_eq ψ nt odd rad J sym F P b H h l u nu free compatible scalarLift pencilLift]
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_natCast,AddChar.norm_apply,one_mul,gauss_norm ψ nt odd]
  apply mul_le_mul_of_nonneg_left _ (by unfold residueSize; positivity)
  let c := coefficients J F P b H h l u
  by_cases nh : normForm h H=0
  · simp [scalarSum,movingEightScalePairSum,movingEightRayEndpoints,nh,residueSize]; positivity
  by_cases nd : detForm h P=0
  · simp [scalarSum,movingEightScalePairSum,movingEightRayEndpoints,nd,residueSize]; positivity
  apply (movingEight_singularScaleRows ψ nt odd (normForm h H) (detForm h P) (homogeneous_linearPullback _ hH)
    (detHom h P) nh nd u (eval ![1,0] (b 0)) (parallel P b H h l u) (h 5) (c 0) (c 1) (c 2) (c 3) nu P.M₀.rank).1
  rcases active with ⟨i,hi⟩|parity
  · fin_cases i <;> tauto
  · tauto

/-- On the surviving endpoint chart the flat even-rank fixed scalar has
the explicit q(q-1) main term times its original Gauss and character
factors; the omitted ratios cost at most 14q before these factors. -/
theorem fixed_flatApprox (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) (rad : Bool)
    (J : Mat k 2) (sym : J.IsSymm) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hH : H.IsHomogeneous 2) (h l : Vec k 8) (u : k) (nu : u ≠ 0) (free : ray rad P b H=0)
    (compatible : project rad l+u • displacement rad P b H h=0)
    (scalarLift : P.M₀ *ᵥ (J *ᵥ linearTwist P b H h l u) = linearTwist P b H h l u)
    (pencilLift : P.M₀ *ᵥ (J *ᵥ pencilTwist P) = pencilTwist P)
    (nh : normForm h H ≠ 0) (nd : detForm h P ≠ 0)
    (live : eval ![1,0] (b 0) ≠ 0 ∨ h 5 ≠ 0 ∨ parallel P b H h l u ≠ 0)
    (flat : coefficients J F P b H h l u=0) (parity : Even P.M₀.rank) :
    let q : ℂ := Fintype.card k
    ‖fixed ψ rad F P b H h l u - (q*(ψ (u*eval h F)*gauss ψ P))*(q*(q-1))‖ ≤
      residueSize k*residueSize k^(2-(P.M₀.rank:ℝ)/2)*(residueSize k*14) := by
  intro q
  rw [fixed_eq ψ nt odd rad J sym F P b H h l u nu free compatible scalarLift pencilLift,←mul_sub,
    norm_mul,norm_mul,norm_mul,Complex.norm_natCast,AddChar.norm_apply,one_mul,gauss_norm ψ nt odd]
  apply mul_le_mul_of_nonneg_left _ (by unfold residueSize; positivity)
  let c := coefficients J F P b H h l u
  exact (movingEight_singularScaleRows ψ nt odd (normForm h H) (detForm h P) (homogeneous_linearPullback _ hH)
    (detHom h P) nh nd u (eval ![1,0] (b 0)) (parallel P b H h l u) (h 5) (c 0) (c 1) (c 2) (c 3) nu P.M₀.rank).2
    live (congrFun flat 0) (congrFun flat 1) (congrFun flat 3) (congrFun flat 2) parity

end DimensionGrowth.MovingEightFreeRay
