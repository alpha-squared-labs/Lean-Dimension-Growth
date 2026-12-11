/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxCutoff
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Integral-basis boxes used to extend characters of the original Minkowski
lattice to a residue field.  The volume ratio is fixed, and all reduction
maps are injective on the required boxes at the given large prime. -/

public noncomputable section
open NumberField Module Filter
open scoped Classical
namespace DimensionGrowth

variable {K : Type} [Field K]

private def basisBox {d : ℕ} (b : Basis (Fin d) ℤ (𝓞 K)) (n T : ℕ) : Finset (Vec (𝓞 K) n) :=
  let side := Finset.Icc (-(T:ℤ)) T
  let scalar := (Fintype.piFinset (fun _ : Fin d ↦ side)).map b.equivFun.symm.toEquiv.toEmbedding
  Fintype.piFinset (fun _ : Fin n ↦ scalar)

private theorem basisBox_mem {d n T : ℕ} (b : Basis (Fin d) ℤ (𝓞 K)) (x : Vec (𝓞 K) n) :
    x∈basisBox b n T ↔ ∀ i j, |b.equivFun (x i) j|≤(T:ℤ) := by
  simp [basisBox,Fintype.mem_piFinset,abs_le]

private theorem basisBox_card {d : ℕ} (b : Basis (Fin d) ℤ (𝓞 K)) (n T : ℕ) :
    (basisBox b n T).card=(2*T+1)^(d*n) := by
  have side : (Finset.Icc (-(T:ℤ)) T).card=2*T+1 := by rw [Int.card_Icc];omega
  simp [basisBox,Fintype.card_piFinset,side,pow_mul]

/-- On every fixed-width Minkowski box and for all sufficiently large heights
two integral-basis boxes provide the hypotheses for local character extension.
The support of the smaller box and both injectivity assertions refer to the
original large prime. -/
theorem residueCharacterBoxes (K : Type) [Field K] [NumberField K] (n : ℕ)
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) {P : ℝ} (po : 1≤P) :
    ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ J∈primeDyad K (B^(6/5:ℝ)),
      ∃ A D : Finset (Vec (𝓞 K) n), D.Nonempty ∧
        A.card≤2^(finrank ℚ K*n)*D.card ∧
        Set.InjOn (fun x : Vec (𝓞 K) n ↦ Ideal.Quotient.mk J ∘ x) (A:Set _) ∧
        Set.InjOn (fun x : Vec (𝓞 K) n ↦ Ideal.Quotient.mk J ∘ x) (D:Set _) ∧
        ∀ x : Vec (𝓞 K) n, (∀ i,integralWidth (x i:K) (P*B)) → ∀ v∈D,x-v∈A := by
  let d := finrank ℚ K
  have dp : 0<d := finrank_pos
  obtain ⟨H,ho,basis⟩ := basisWidth_comparison b
  let M := (H*(2*(H*P+1)))^d
  have mp : 0<M := by dsimp only [M];positivity
  obtain ⟨B₀,sep⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).eventually_gt_atTop (2^d*M))
  refine ⟨max 1 B₀,?_⟩
  intro B high J big
  have bo : 1≤B := (le_max_left ..).trans high
  have bp := zero_lt_one.trans_le bo
  let t := B^(1/(d:ℝ))
  have to' : 1≤t := Real.one_le_rpow bo (by positivity)
  have tp := zero_lt_one.trans_le to'
  have size : t^d=B := by simpa only [t,one_div] using Real.rpow_inv_natCast_pow bp.le dp.ne'
  let T := ⌈H*P*t⌉₊
  have tp' : 0≤H*P*t := by positivity
  have cap : (T:ℝ)≤(H*P+1)*t := (Nat.ceil_lt_add_one tp').le.trans (by nlinarith)
  let A := basisBox b n (2*T)
  let D := basisBox b n T
  have sub : D⊆A := by
    intro x hx
    apply (basisBox_mem b x).mpr
    intro i j
    exact ((basisBox_mem b x).mp hx i j).trans (by push_cast;omega)
  have denom : D.Nonempty := ⟨0,(basisBox_mem b _).mpr (by simp)⟩
  have room : 2^d*(M*B)<(J.absNorm:ℝ) := by
    calc
      _ = (2^d*M)*B := by ring
      _ < B^(1/5:ℝ)*B := mul_lt_mul_of_pos_right (sep B ((le_max_right ..).trans high)) bp
      _ = B^(6/5:ℝ) := by rw [←Real.rpow_add_one bp.ne'];norm_num
      _ ≤ _ := big.2.2.1
  have outer (x : Vec (𝓞 K) n) (hx : x∈A) (i : Fin n) : integralWidth (x i:K) (M*B) := by
    refine ⟨(x i).isIntegral_coe,fun v ↦ ?_⟩
    have coord (j) : |(b.equivFun (x i) j:ℝ)|≤2*((H*P+1)*t) := by
      have inside := (basisBox_mem b x).mp hx i j
      have le : |(b.equivFun (x i) j:ℝ)|≤(2:ℝ)*T := by exact_mod_cast inside
      linarith
    have h := (basis (x i) (2*((H*P+1)*t)) (by positivity)).2 coord v
    exact (pow_le_pow_left₀ (apply_nonneg ..) h d).trans_eq (by
      rw [show H*(2*((H*P+1)*t))=(H*(2*(H*P+1)))*t by ring,mul_pow,size])
  have inj : Set.InjOn (fun x : Vec (𝓞 K) n ↦ Ideal.Quotient.mk J ∘ x) (A:Set _) := by
    intro x hx y hy eq
    funext i
    apply reduction_injective_on_coset (⊤ : Ideal (𝓞 K)) J 0 (mul_nonneg mp.le bp.le)
      (by rw [Ideal.isCoprime_iff_sup_eq,top_sup_eq]) (by simpa using room)
    · exact ⟨Submodule.mem_top,outer x hx i⟩
    · exact ⟨Submodule.mem_top,outer y hy i⟩
    · exact congrFun eq i
  refine ⟨A,D,denom,?_,inj,inj.mono sub,?_⟩
  · show (basisBox b n (2*T)).card ≤ 2^(d*n)*(basisBox b n T).card
    rw [basisBox_card,basisBox_card,←mul_pow]
    exact Nat.pow_le_pow_left (show 2*(2*T)+1≤2*(2*T+1) by omega) _
  intro x within v hv
  apply (basisBox_mem b _).mpr
  intro i j
  have hx (w : InfinitePlace K) : w (x i:K)≤P*t := by
    apply le_of_pow_le_pow_left₀ dp.ne' (by positivity)
    rw [mul_pow,size]
    exact ((within i).2 w).trans (mul_le_mul_of_nonneg_right (le_self_pow₀ po dp.ne') bp.le)
  have ci := (basis (x i) (P*t) (by positivity)).1 hx j
  have cb : |(b.equivFun (x i) j:ℝ)|≤(T:ℝ) := ci.trans (by rw [←mul_assoc];exact Nat.le_ceil _)
  have xc : |b.equivFun (x i) j|≤(T:ℤ) := by exact_mod_cast cb
  have vc := (basisBox_mem b v).mp hv i j
  change |b.equivFun (x i-v i) j|≤_
  rw [map_sub,Pi.sub_apply]
  exact (abs_sub (b.equivFun (x i) j) (b.equivFun (v i) j)).trans (by push_cast;omega)

end DimensionGrowth
