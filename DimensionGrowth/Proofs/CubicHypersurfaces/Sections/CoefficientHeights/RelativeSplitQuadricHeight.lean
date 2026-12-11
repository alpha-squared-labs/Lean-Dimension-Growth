/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SplitPolarFrameHeight
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SplitPolarLocalHeight
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SplitPolarFrameHeight
import all DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ConicPolarCofactorHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples

/-! If a quadric splits on a ground subspace, both factors contribute
their original Plücker height, including when they coincide. -/
public noncomputable section
open Matrix Module MvPolynomial Height
namespace DimensionGrowth

private theorem splitMatrix_place {k : Type} [Field k] [CharZero k] {n r : ℕ} [Nonempty (Fin n)]
    (A : Matrix (Fin r) (Fin n) k) (M : Mat k n) (z l : Vec k n)
    (pair : ∀ x y,A *ᵥ x=0 → A *ᵥ y=0 → x ⬝ᵥ M*ᵥy=(z ⬝ᵥ x)*(l ⬝ᵥ y)+(z ⬝ᵥ y)*(l ⬝ᵥ x))
    (v : AbsoluteValue k ℝ) {c : ℝ} (hc : 1≤c) (cost : IsNonarchimedean v ∨ ((r+1:ℕ)≤c ∧ 2≤c))
    (i j : Fin (r+1)→Fin n) :
    v ((2:k)*rowMinor (prependFlagRow z A) i*rowMinor (prependFlagRow l A) j) ≤
      c^4*(⨆ d,v (rowMinor A d))^2*(⨆ b : Fin n × Fin n,v (M b.1 b.2)) := by
  let P := ⨆ d,v (rowMinor A d)
  let V := ⨆ b : Fin n × Fin n,v (M b.1 b.2)
  let X := binaryOutputLift (rowMinor A)
  have pc (b) : v (rowMinor A b)≤P := Finite.le_ciSup (fun d ↦ v (rowMinor A d)) b
  have entry (a b : Fin n) : v (M a b)≤V := Finite.le_ciSup (fun j : Fin n × Fin n ↦ v (M j.1 j.2)) (a,b)
  have mx (a : Fin n) (b) : v ((M*ᵥX b) a)≤c*(P*V) := by
    apply cofactorLinear_bound v hc (cost.imp_right And.left) _ _ (dotProductEquiv k _ (M.row a)) pc
    intro h
    change v (M.row a ⬝ᵥ Pi.single h 1)≤V
    rw [dotProduct_single_one]
    exact entry a h
  let Z := c*(P*(c*(P*V)))
  have bound (a b) : v (X a ⬝ᵥ M*ᵥX b)≤Z := by
    rw [dotProduct_comm]
    apply cofactorLinear_bound v hc (cost.imp_right And.left) _ _ (dotProductEquiv k _ (M*ᵥX b)) pc
    intro h
    change v ((M*ᵥX b) ⬝ᵥ Pi.single h 1)≤_
    rw [dotProduct_single_one]
    exact mx h b
  let f (a b) := (2:k)*(z ⬝ᵥ X a)*(l ⬝ᵥ X b)
  have h (a b) := pair (X a) (X b) (binaryOutputLift_in_kernel A a) (binaryOutputLift_in_kernel A b)
  have both (a b) : f a b+f b a=2*(X a ⬝ᵥ M*ᵥX b) := by rw [h]; dsimp [f]; ring
  have diag (a) : f a a=X a ⬝ᵥ M*ᵥX a := by rw [h]; dsimp [f]; ring
  have two : v (2:k)≤c := by
    have q := binaryChart_sumBound (ι:=Fin 2) v hc (by simpa using cost.imp_right And.right)
      (fun _ ↦ (1:k)) (T:=1) (by simp)
    simpa using q
  have pos := (v.nonneg _).trans (bound i i)
  have ord := orderedFactor_bound v hc (cost.imp_right And.right) pos (f i j) (f j i)
    (by rw [both,map_mul];exact mul_le_mul two (bound i j) (v.nonneg _) (zero_le_one.trans hc))
    (by rw [show f i j*f j i=f i i*f j j by dsimp [f];ring,diag,diag,map_mul,sq]
        exact mul_le_mul (bound i i) (bound j j) (v.nonneg _) pos)
  simpa only [f,X,binaryOutputLift_dot] using ord.trans_eq (show c^2*Z=c^4*P^2*V by dsimp only [Z];ring)

theorem relativeSplitQuadric_height (K : Type) [Field K] [NumberField K] (n r : ℕ) :
    ∃ C≥(1:ℝ),∀ (D : Submodule K (Vec K n)) (M : Mat K n) (g h : Vec K n →ₗ[K] K),
      finrank K D+r=n → (∃ x∈D,g x≠0) → (∃ x∈D,h x≠0) →
      (∀ x y,x∈D → y∈D → x ⬝ᵥ M*ᵥy=g x*h y+g y*h x) →
      planeHeight (D⊓g.ker)*planeHeight (D⊓h.ker) ≤ C*planeHeight D^2*mulHeight (fun b : Fin n × Fin n ↦ M b.1 b.2) := by
  classical
  let c := max (r+1:ℕ) 2
  have hc : (1:ℝ)≤c := by exact_mod_cast (by dsimp [c];omega : 1≤c)
  refine ⟨(c^4:ℝ)^finrank ℚ K,one_le_pow₀ (one_le_pow₀ hc),?_⟩
  intro D M g h dim ng nh pair
  obtain ⟨A,sur,ker⟩ := kernelMatrix D dim
  let row := (dotProductEquiv K (Fin n)).symm
  let U := prependFlagRow (row g) A
  let W := prependFlagRow (row h) A
  obtain ⟨su,ku⟩ := nextPolarRow A sur g (ker ▸ ng)
  obtain ⟨sw,kw⟩ := nextPolarRow A sur h (ker ▸ nh)
  rw [ker] at ku kw
  have ind {m} (T : Matrix (Fin m) (Fin n) K) (onto : Function.Surjective T.mulVec) : LinearIndependent K T.row :=
    linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Set.finrank,T.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp onto])
  obtain ⟨i,ni⟩ := some_minor_ne_zero U (ind _ su)
  obtain ⟨j,nj⟩ := some_minor_ne_zero W (ind _ sw)
  obtain ⟨a,na⟩ := some_minor_ne_zero A (ind _ sur)
  let _ : Nonempty (Fin n) := ⟨i 0⟩
  let tensor (b : Fin n × Fin n) := M b.1 b.2
  let y (s : (Fin r→Fin n) × Fin n × Fin n) := (rowMinor A s.1)^2*tensor s.2
  let p (s : (Fin (r+1)→Fin n) × (Fin (r+1)→Fin n)) := rowMinor U s.1*rowMinor W s.2
  have locate (v : AbsoluteValue K ℝ) {d : ℝ} (hd : 1≤d) (cost : IsNonarchimedean v ∨ ((r+1:ℕ)≤d ∧ 2≤d)) (b e) :=
    splitMatrix_place A M (row g) (row h) (fun x y hx hy ↦ by
      have evaluation (l : Vec K n →ₗ[K] K) (v : Vec K n) : row l ⬝ᵥ v=l v :=
        DFunLike.congr_fun ((dotProductEquiv K _).apply_symm_apply l) v
      rw [evaluation,evaluation,evaluation,evaluation]
      exact pair _ _ (ker ▸ hx) (ker ▸ hy)) v hd cost b e
  have arch : ((r+1:ℕ):ℝ)≤c ∧ (2:ℝ)≤c := ⟨by exact_mod_cast le_max_left (r+1) 2,by exact_mod_cast le_max_right (r+1) 2⟩
  have nt : tensor≠0 := by
    intro eq
    let v := (Classical.arbitrary (NumberField.InfinitePlace K)).val
    have bound := locate v hc (Or.inr arch) i j
    change v ((2:K)*rowMinor U i*rowMinor W j)≤_*_* (⨆ b,v (tensor b)) at bound
    rw [eq] at bound
    simp only [Pi.zero_apply,map_zero,ciSup_const,mul_zero] at bound
    exact (v.pos (mul_ne_zero (mul_ne_zero (by norm_num) ni) nj)).not_ge bound
  obtain ⟨b,nb⟩ := Function.ne_iff.mp nt
  have nz : y≠0 := fun eq ↦ mul_ne_zero (pow_ne_zero 2 na) nb (congrFun eq (a,b))
  have loc (v : AbsoluteValue K ℝ) {d : ℝ} (hd : 1≤d) (cost : IsNonarchimedean v ∨ ((r+1:ℕ)≤d ∧ 2≤d)) (s) :
      v (((2:K) • p) s)≤d^4*(⨆ j,v (y j)) := by
    obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f:=fun i ↦ v (rowMinor A i))
    obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f:=fun j ↦ v (tensor j))
    have q := locate v hd cost s.1 s.2
    change v ((2:K)*rowMinor U s.1*rowMinor W s.2)≤d^4*(⨆ i,v (rowMinor A i))^2*(⨆ j,v (tensor j)) at q
    rw [←hi,←hj,mul_assoc (d^4),←map_pow,←map_mul] at q
    exact (show v (((2:K) • p) s)=v ((2:K)*rowMinor U s.1*rowMinor W s.2) from congrArg v (mul_assoc ..).symm).le.trans
      (q.trans (mul_le_mul_of_nonneg_left (Finite.le_ciSup (fun i ↦ v (y i)) (i,j)) (pow_nonneg (zero_le_one.trans hd) _)))
  have raw := height_of_placeBounds ((2:K) • p) nz (one_le_pow₀ hc (n:=4))
    (fun v s ↦ loc v hc (Or.inr arch) s) (fun v hv s ↦ by simpa using loc v le_rfl (Or.inl hv) s)
  rw [mulHeight_smul_eq_mulHeight _ (by norm_num : (2:K)≠0),NumberField.totalWeight_eq_finrank] at raw
  have py : mulHeight y=mulHeight (rowMinor A)^2*mulHeight tensor := by
    simpa only [y,Pi.pow_apply,mulHeight_pow] using mulHeight_fun_mul_eq
      (show (rowMinor A)^2≠0 from fun eq ↦ pow_ne_zero 2 na (congrFun eq a)) nt
  have pp : mulHeight p=mulHeight (rowMinor U)*mulHeight (rowMinor W) :=
    mulHeight_fun_mul_eq (fun eq ↦ ni (congrFun eq i)) (fun eq ↦ nj (congrFun eq j))
  rw [pp,py,←commonKernel_planeHeight A (ind _ sur),ker] at raw
  rw [←ku,←kw,commonKernel_planeHeight _ (ind _ su),commonKernel_planeHeight _ (ind _ sw)]
  exact raw.trans_eq (mul_assoc ..).symm

end DimensionGrowth
