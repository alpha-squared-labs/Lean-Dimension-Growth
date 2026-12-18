/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.UnequalGrid
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames
public import DimensionGrowth.Sharp.ShiftLattice
import Mathlib.Tactic

/-! Exact endpoint. Adapted from GrassmannFrames. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpCongruence

theorem reps (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ M ≥ (1:ℝ), ∀ (V : Submodule (𝓞 K) (Vec (𝓞 K) n)) (B : ℝ), 0 < B →
      Submodule.span K (emb '' layer V B) = ⊤ →
      ∀ x : Vec (𝓞 K) n, ∃ y : Vec (𝓞 K) n, x-y ∈ V ∧ emb y ∈ integralBox K n (M*B) := by
  classical
  obtain ⟨c,hc,round⟩ := nearest K
  let d := finrank ℚ K
  have hd : 0 < d := finrank_pos
  let M := max 1 (((n:ℝ)*c)^d)
  refine ⟨M,le_max_left ..,?_⟩
  intro V B bp full x
  let S := layer V B
  let f (y : S) := emb y.val
  have ran : Set.range f = emb '' S := by ext; simp [f]
  obtain ⟨κ,a,_,span,ind⟩ := exists_linearIndependent' K f
  let _ := ind.finite
  let _ := Fintype.ofFinite κ
  let b := Basis.mk ind (by rw [span,ran,show Submodule.span K (emb '' S)=⊤ from full])
  have card : Fintype.card κ = n := by rw [←finrank_eq_card_basis b]; simp [Vec]
  let u := b.repr (emb x)
  choose z hz using fun i ↦ round (u i)
  let p := ∑ i, z i • (a i).val
  have mem : p ∈ V := V.sum_mem fun i _ ↦ V.smul_mem _ (a i).property.1
  refine ⟨x-p,by simpa,fun j ↦ (x j-p j).isIntegral_coe,?_⟩
  intro j v
  have bj (i : κ) : b i j = emb (a i).val j := by
    rw [show b i = (f ∘ a) i from Basis.mk_apply ..]
    rfl
  have eq : emb (x-p) j = ∑ i, (u i - (z i:K)) * b i j := by
    have e : (∑ i, u i*b i j) = emb x j := by
      simpa [u,Finset.sum_apply] using congrFun (b.sum_repr (emb x)) j
    simp only [sub_mul,Finset.sum_sub_distrib,e,emb_sub,Pi.sub_apply]
    congr 1
    simp [bj,emb,p,Finset.sum_apply,RingOfIntegers.coe_eq_algebraMap]
  let R := B^((d:ℝ)⁻¹)
  have hr : 0 ≤ R := Real.rpow_nonneg bp.le _
  have er : R^d = B := Real.rpow_inv_natCast_pow bp.le hd.ne'
  have val : v (emb (x-p) j) ≤ n*c*R := by
    rw [eq]
    calc
      _ ≤ ∑ i, v ((u i - (z i:K))*b i j) := v.val.sum_le ..
      _ ≤ ∑ _i : κ, c*R := Finset.sum_le_sum fun i _ ↦ by
        change v ((u i - (z i:K))*b i j) ≤ _
        rw [map_mul,bj]
        exact mul_le_mul (hz i v) (le_of_pow_le_pow_left₀ hd.ne' hr
          (((a i).property.2.2 j v).trans_eq er.symm)) (apply_nonneg ..) (zero_le_one.trans hc)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul,mul_assoc]
  apply (pow_le_pow_left₀ (apply_nonneg ..) val d).trans
  rw [mul_pow,er]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) bp.le

end DimensionGrowth.SharpCongruence
