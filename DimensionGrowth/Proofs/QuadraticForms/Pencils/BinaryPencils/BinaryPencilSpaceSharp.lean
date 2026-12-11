/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilCoordinateSharp
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilCoordinateSharp
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareSpaceSharp
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import Mathlib.Algebra.MvPolynomial.Funext

/-! A fixed height bound on two free directions suffices for the sharp
estimate. All coefficients and the binary normal quotient remain uniform. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Pointwise
namespace DimensionGrowth.BinaryOutputCoordinates

def pencilDirections {k : Type} [Field k] {n : ℕ} (F : Poly k n) (U : Submodule k (Vec k n)) : Prop :=
  finrank k U=2 ∧ ∃ (L : Vec k n →ₗ[k] Vec k 2) (D : U →ₗ[k] Poly k 2),
    Function.Surjective L ∧ U≤L.ker ∧ Function.Injective D ∧ (∀ a,(D a).IsHomogeneous 2) ∧
    homogeneousSubmodule (Fin 2) k 1 * D.range=homogeneousSubmodule (Fin 2) k 3 ∧
    ∀ x (a : U),eval (x+a.val) F=eval x F+eval (L x) (D a)

private theorem normal_span {k : Type} [Field k] [Infinite k] {n : ℕ}
    (L : Vec k n →ₗ[k] Vec k 2) (sur : Function.Surjective L) :
    Submodule.span k (Set.range (pencilNormal L))=homogeneousSubmodule (Fin 2) k 1 := by
  let U := Submodule.span k (Set.range (pencilNormal L))
  have le : U≤homogeneousSubmodule (Fin 2) k 1 := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact ((isHomogeneous_X k 1).C_mul _).sub ((isHomogeneous_X k 0).C_mul _))
  apply le_antisymm le
  rw [homogeneousSubmodule_one_eq_span_X]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have normal (x : Vec k n) : C (L x 0)*X 1-C (L x 1)*X 0∈U := by
    have eq : ∑ j,x j • pencilNormal L j=C (L x 0)*X 1-C (L x 1)*X 0 := by
      apply MvPolynomial.funext
      intro t
      simp only [map_sum,smul_eq_C_mul,map_mul,eval_C,map_sub,eval_X]
      change x ⬝ᵥ (fun j ↦ eval t (pencilNormal L j))=_
      rw [dotProduct_comm,normal_dot]
      ring
    rw [←eq]
    exact U.sum_mem fun j _ ↦ U.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
  fin_cases i
  · obtain ⟨x,hx⟩ := sur ![0,-1]
    simpa [hx] using normal x
  · obtain ⟨x,hx⟩ := sur ![1,0]
    simpa [hx] using normal x

private theorem complete_of_range {k : Type} [Field k] [Infinite k] {n : ℕ}
    (L : Vec k n →ₗ[k] Vec k 2) (sur : Function.Surjective L) (Q : Fin 2 → Poly k 2)
    (full : homogeneousSubmodule (Fin 2) k 1 * Submodule.span k (Set.range Q)=homogeneousSubmodule (Fin 2) k 3) :
    completePencilGraph (pencilNormal L) Q := by
  rw [←normal_span L sur,Submodule.span_mul_span] at full
  have eq : Set.range (fun z : Fin n × Fin 2 ↦ pencilNormal L z.1*Q z.2)=Set.range (pencilNormal L)*Set.range Q := by
    ext x
    constructor
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
      exact ⟨⟨i,j⟩,rfl⟩
  exact (congrArg (Submodule.span k) eq).trans full

private def pencilFrame {k : Type} [Field k] {m : ℕ} (F : Poly k ((m+3)+2)) : Prop :=
  ∃ (L : Vec k (m+3) →ₗ[k] Vec k 2) (Q : Fin 2 → Poly k 2) (G : Vec k (m+3) → k),
    Function.Surjective L ∧ (∀ i,(Q i).IsHomogeneous 2) ∧ LinearIndependent k Q ∧
    completePencilGraph (pencilNormal L) Q ∧
    ∀ x a,eval (Fin.append x a) F=(fun i ↦ eval (L x) (Q i)) ⬝ᵥ a+G x

private theorem pencil_chart {k : Type} [Field k] [Infinite k] (m : ℕ)
    (U : Submodule k (Vec k ((m+3)+2))) (dim : finrank k U=2) :
    ∃ e : Vec k ((m+3)+2) ≃ₗ[k] Vec k ((m+3)+2),∀ F : Poly k ((m+3)+2),
      pencilDirections F U → pencilFrame (m:=m) (linearPullback e.toLinearMap F) := by
  obtain ⟨W,comp⟩ := U.exists_isCompl
  let add := W.prodEquivOfIsCompl U comp.symm
  have size := add.finrank_eq
  rw [finrank_prod,dim,finrank_fin_fun] at size
  let left := (Module.finBasisOfFinrankEq k W (show finrank k W=m+3 by omega)).equivFun.symm
  let b := Module.finBasisOfFinrankEq k U dim
  let right := b.equivFun.symm
  let E := (left.prodCongr right).trans add
  let e := (splitEndpointCoordinates k (m+3) 2).trans E
  refine ⟨e,?_⟩
  rintro F ⟨_,L,D,sur,ker,inj,quad,full,trans⟩
  let I := W.subtype.comp left.toLinearMap
  let P := L.comp I
  have source (x : Vec k (m+3)) (a : Vec k 2) : e (Fin.append x a)=I x+(right a).val := by
    change E ((splitEndpointCoordinates k (m+3) 2) (Fin.append x a))=I x+(right a).val
    rw [show (splitEndpointCoordinates k (m+3) 2) (Fin.append x a)=(x,a) from
      (splitEndpointCoordinates k (m+3) 2).apply_symm_apply (x,a)]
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
  have output : Submodule.span k (Set.range Q)=D.range := by
    rw [show Set.range Q=D '' Set.range b from Set.range_comp D b,←Submodule.map_span,b.span_eq,Submodule.map_top]
  refine ⟨P,Q,(fun x ↦ eval (I x) F),onto,fun _ ↦ quad _,ind,complete_of_range P onto Q (by rwa [output]),?_⟩
  intro x a
  rw [eval_linearPullback]
  change eval (e (Fin.append x a)) F=_
  rw [source,trans]
  change eval (I x) F+eval (P x) (D (right a))=_
  have unpack : right a=∑ i,a i • b i := b.equivFun_symm_apply _
  simp only [unpack,map_sum,map_smul,smul_eq_C_mul,map_mul,eval_C,dotProduct,Q,Function.comp_apply]
  rw [add_comm];congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm ..

private theorem pencilFrame_zeroBox (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ C>(0:ℝ),∀ (F : Poly K ((m+3)+2)) (B : ℝ),pencilFrame (m:=m) F → 1≤B →
      CardBound (zeroBox F B) (C*B^(m+3)) := by
  obtain ⟨C,cp,count⟩ := pencilSolutions_sharp K m
  refine ⟨C,cp,?_⟩
  rintro F B ⟨L,Q,G,sur,quad,ind,full,read⟩ big
  let e := splitEndpointCoordinates K (m+3) 2
  have bound := count L sur Q quad ind full G B big
  have maps : Set.MapsTo e (zeroBox F B) (pencilSolutions L Q G B) := by
    rintro x ⟨hx,van⟩
    have small {j : ℕ} (b : Fin j → Fin ((m+3)+2)) : x ∘ b∈integralBox K j B :=
      ⟨fun i ↦ hx.1 (b i),fun i ↦ hx.2 (b i)⟩
    refine ⟨small _,small _,(read (e x).1 (e x).2).symm.trans ?_⟩
    change eval (e.symm (e x)) F=0
    rwa [e.symm_apply_apply]
  exact ⟨Set.Finite.of_injOn maps e.injective.injOn bound.1,(Nat.cast_le.mpr
    (Set.ncard_le_ncard_of_injOn _ maps e.injective.injOn bound.1)).trans bound.2⟩

/-- Constants depend only on K, the original dimension and A. The
height of every containing free three-space is unrestricted. -/
theorem pencilDirections_height_count (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) :
    sharp K n (fun F _ ↦ 5≤n ∧ ∃ U,pencilDirections F U ∧ planeHeight U≤A) := by
  classical
  by_cases dim : 5≤n
  swap
  · exact ⟨1,by norm_num,fun _ _ _ _ h ↦ (dim h.1).elim⟩
  obtain ⟨m,rfl⟩ : ∃ m,n=(m+3)+2 := ⟨n-5,by omega⟩
  let n := (m+3)+2
  let S := {U : Submodule K (Vec K n) | finrank K U=2 ∧ planeHeight U≤max 1 A}
  obtain ⟨_,_,count⟩ := ambientSubspaces_height_count K n 2 (by decide) 1 (by norm_num)
  let _ := (count (max 1 A) (le_max_left ..)).1.fintype
  choose e chart using fun U : S ↦ pencil_chart m U.val U.property.1
  choose r unit project using fun U : S ↦ projectiveBoxInCoordinates (e U)
  let R := 1+∑ U : S,r U
  have ru : 1≤R := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ zero_le_one.trans (unit i))
  have le (i : S) : r i≤R := (Finset.single_le_sum (fun j _ ↦ zero_le_one.trans (unit j))
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨C,pc,box⟩ := pencilFrame_zeroBox K m
  refine ⟨C*R^(m+3),mul_pos pc (pow_pos (zero_lt_one.trans_le ru) _),?_⟩
  rintro F geo B big ⟨_,U,h,small⟩
  let i : S := ⟨U,h.1,small.trans (le_max_right ..)⟩
  have bo : 1≤B := by linarith
  have b := box _ _ (chart i F h) (one_le_mul_of_one_le_of_one_le (unit i) bo)
  have price := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans (unit i)) (zero_le_one.trans bo))
    (mul_le_mul_of_nonneg_right (le i) (zero_le_one.trans bo)) (m+3)) pc.le
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr (project i F geo.1 B bo)).trans (b.2.trans (price.trans_eq ?_))⟩
  rw [show (((m+3)+2:ℕ):ℝ)-2+0=(m+3:ℕ) by push_cast;ring,Real.rpow_natCast,mul_pow,mul_assoc]

end DimensionGrowth.BinaryOutputCoordinates
