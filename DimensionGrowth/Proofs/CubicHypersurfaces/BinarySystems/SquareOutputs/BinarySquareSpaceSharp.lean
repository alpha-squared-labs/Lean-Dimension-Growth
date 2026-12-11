/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareCoordinateSharp
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts

/-! The free coefficient directions may vary with the equation in any
bounded-height set of original number-field three-spaces. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates

/-- Translation along the given subspace adds a full independent system
of quadratic forms in the same two normal variables. -/
def squareSpace {k : Type} [Field k] {n : ℕ} (F : Poly k n) (U : Submodule k (Vec k n)) : Prop :=
  ∃ (L : Vec k n →ₗ[k] Vec k 2) (D : U →ₗ[k] Poly k 2),Function.Surjective L ∧ U≤L.ker ∧
    Function.Injective D ∧ (∀ a,(D a).IsHomogeneous 2) ∧
    ∀ x (a : U),eval (x+a.val) F=eval x F+eval (L x) (D a)

set_option maxHeartbeats 800000 in
private theorem squareSpace_chart {k : Type} [Field k] (m : ℕ) (U : Submodule k (Vec k ((m+3)+3)))
    (dim : finrank k U=3) :
    ∃ e : Vec k ((m+3)+3) ≃ₗ[k] Vec k ((m+3)+3),∀ F : Poly k ((m+3)+3),
      squareSpace F U → frame (m:=m) (linearPullback e.toLinearMap F) := by
  obtain ⟨W,comp⟩ := U.exists_isCompl
  let add := W.prodEquivOfIsCompl U comp.symm
  have size := add.finrank_eq
  rw [finrank_prod,dim,finrank_fin_fun] at size
  let left := (Module.finBasisOfFinrankEq k W (show finrank k W=m+3 by omega)).equivFun.symm
  let b := Module.finBasisOfFinrankEq k U dim
  let right := b.equivFun.symm
  let E := (left.prodCongr right).trans add
  let e := (splitEndpointCoordinates k (m+3) 3).trans E
  refine ⟨e,?_⟩
  intro F
  rintro ⟨L,D,sur,ker,inj,quad,trans⟩
  let I := W.subtype.comp left.toLinearMap
  let P := L.comp I
  have source (x : Vec k (m+3)) (a : Vec k 3) : e (Fin.append x a)=I x+(right a).val := by
    change E ((splitEndpointCoordinates k (m+3) 3) (Fin.append x a))=I x+(right a).val
    rw [show (splitEndpointCoordinates k (m+3) 3) (Fin.append x a)=(x,a) from
      (splitEndpointCoordinates k (m+3) 3).apply_symm_apply (x,a)]
    rfl
  have onto : Function.Surjective P := by
    intro t
    obtain ⟨x,hx⟩ := sur t
    obtain ⟨⟨y,a⟩,rfl⟩ := E.surjective x
    have h : L (I y+(right a).val)=t := hx
    rw [map_add,show L (right a).val=0 from ker (right a).property,add_zero] at h
    exact ⟨y,h⟩
  let Q := D ∘ b
  have ind : LinearIndependent k Q := b.linearIndependent.map' D (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨Equiv.refl _,P,Q,(fun x ↦ eval (I x) F),onto,fun i ↦ quad _,ind,?_⟩
  intro x a
  rw [show Fin.append x a ∘ (Equiv.refl _).symm=Fin.append x a from rfl,eval_linearPullback]
  change eval (e (Fin.append x a)) F=_
  rw [source,trans]
  change eval (I x) F+eval (P x) (D (right a))=_
  have unpack : right a=∑ i,a i • b i := b.equivFun_symm_apply _
  simp only [unpack,map_sum,map_smul,smul_eq_C_mul,map_mul,eval_C,dotProduct,Q,Function.comp_apply]
  rw [add_comm];congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm ..

/-- Height is measured on the three-space itself. For fixed bound A,
a single constant works for all binary quotients and all residuals. -/
theorem boundedSquareSpace_sharp (K : Type) [Field K] [NumberField K] (m : ℕ) (A : ℝ) :
    sharp K ((m+3)+3) (fun F _ ↦ ∃ U : Submodule K (Vec K ((m+3)+3)),
      finrank K U=3 ∧ planeHeight U≤A ∧ squareSpace F U) := by
  classical
  let n := (m+3)+3
  let S := {U : Submodule K (Vec K n) | finrank K U=3 ∧ planeHeight U≤max 1 A}
  obtain ⟨_,_,count⟩ := ambientSubspaces_height_count K n 3 (by decide) 1 (by norm_num)
  let _ := (count (max 1 A) (le_max_left ..)).1.fintype
  choose e chart using fun U : S ↦ squareSpace_chart m U.val U.property.1
  choose r unit project using fun U : S ↦ projectiveBoxInCoordinates (e U)
  let R := 1+∑ U : S,r U
  have ru : 1≤R := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ zero_le_one.trans (unit i))
  have le (i : S) : r i≤R := (Finset.single_le_sum (fun j _ ↦ zero_le_one.trans (unit j))
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨C,pc,box⟩ := zeroBox_sharp K m
  refine ⟨C*R^(m+4),mul_pos pc (pow_pos (zero_lt_one.trans_le ru) _),?_⟩
  rintro F geo B big ⟨U,dim,small,h⟩
  let i : S := ⟨U,dim,small.trans (le_max_right ..)⟩
  have bo : 1≤B := by linarith
  have b := box _ _ (chart i F h) (one_le_mul_of_one_le_of_one_le (unit i) bo)
  have price := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans (unit i)) (zero_le_one.trans bo))
    (mul_le_mul_of_nonneg_right (le i) (zero_le_one.trans bo)) (m+4)) pc.le
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr (project i F geo.1 B bo)).trans (b.2.trans (price.trans_eq ?_))⟩
  rw [show (((m+3)+3:ℕ):ℝ)-2+0=(m+4:ℕ) by push_cast;ring,Real.rpow_natCast,mul_pow,mul_assoc]

end DimensionGrowth.BinaryOutputCoordinates
