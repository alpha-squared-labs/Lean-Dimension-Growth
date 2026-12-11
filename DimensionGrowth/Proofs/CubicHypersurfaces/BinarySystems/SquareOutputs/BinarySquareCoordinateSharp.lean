/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareSlopeHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputCoordinateProjective
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputCoordinateBox
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinaryHeightLayers
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Field.GeomSum

/-! The sharp projective bound over the original number field whenever
three original coordinates multiply a complete system of binary quadrics.
The binary projection and the other terms can depend on the equation. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates

theorem squareSolutions_sharp (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ C>(0:ℝ),∀ (L : Vec K (m+3) →ₗ[K] Vec K 2),Function.Surjective L →
      ∀ (Q : Fin 3 → Poly K 2),(∀ i,(Q i).IsHomogeneous 2) → LinearIndependent K Q →
      ∀ (G : Vec K (m+3) → K) (B : ℝ),1≤B →
      CardBound (solutions (fun x i ↦ eval (L x) (Q i)) G B) (C*B^(m+4)) := by
  classical
  obtain ⟨a,pa,linear⟩ := linearBox K (m+3)
  obtain ⟨c,pc,planes⟩ := free_fibre K
  obtain ⟨δ,dp,d,pd,sources⟩ := squareSlope_sourceHeight K m
  let A := (3:ℝ)^finrank ℚ K
  let r := (2:ℝ)^(-δ)
  have pr : 0<r := by dsimp [r]; positivity
  have sr : r<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr dp)
  let D := (d*(2*c))/(1-r)
  have positive : 0<D := div_pos (by positivity) (sub_pos.mpr sr)
  refine ⟨a*A^3+A^(m+3)*(2*c)+D,by positivity,?_⟩
  intro L sur Q quad ind G B big
  have bp := zero_lt_one.trans_le big
  let H (x : Vec K (m+3)) (i : Fin 3) := eval (L x) (Q i)
  let Y := solutions H G B
  have full (n : ℕ) : CardBound (integralBox K n B) (A^n*B^n) := by
    simpa [A] using supportedIntegralBox_count K (Finset.univ : Finset (Fin n)) big
  have dim : finrank K L.ker=m+1 := by
    have d := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at d
    omega
  have eq := (binaryQuadricBasis_projective Q quad ind).2.1
  let base := {z∈Y | L z.1=0}
  have centre : CardBound base ((a*A^3)*B^(m+4)) := by
    have bnd := nested (fun _ : Vec K (m+3) ↦ integralBox K 3 B) (linear L.ker m dim B big)
      (by positivity : 0≤A^3*B^3) (fun _ _ ↦ full 3)
    apply (bnd.weaken (show a*B^(m+1)*(A^3*B^3)=(a*A^3)*B^(m+4) by ring).le).subset
    exact fun z h ↦ ⟨⟨h.1.1,h.2⟩,h.1.2.1⟩
  let high := {z∈Y | H z.1≠0 ∧ B≤Height.mulHeight (H z.1)}
  have tall : CardBound high ((A^(m+3)*(2*c))*B^(m+4)) := by
    let fibre (x : Vec K (m+3)) := {z∈integralBox K 3 B | H x≠0 ∧ B≤Height.mulHeight (H x) ∧ H x ⬝ᵥ z+G x=0}
    have per (x : Vec K (m+3)) : CardBound (fibre x) ((2*c)*B) := by
      by_cases active : H x≠0 ∧ B≤Height.mulHeight (H x)
      · have small := planes (H x) B B active.1 big active.2 big (G x)
        apply (small.weaken (show c*(B+B^2/B)≤2*c*B by field_simp;linarith)).subset
        exact fun z hz ↦ ⟨hz.1,hz.2.2.2⟩
      have empty : fibre x=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun z hz ↦ active ⟨hz.2.1,hz.2.2.1⟩)
      rw [empty];exact ⟨Set.finite_empty,by simp;positivity⟩
    have bnd := nested fibre (full (m+3)) (by positivity) (fun x _ ↦ per x)
    apply (bnd.weaken (show (A^(m+3)*B^(m+3))*(2*c*B)=(A^(m+3)*(2*c))*B^(m+4) by ring).le).subset
    exact fun z hz ↦ ⟨hz.1.1,hz.1.2.1,hz.2.1,hz.2.2,hz.1.2.2⟩
  let low := {z∈Y | H z.1≠0 ∧ Height.mulHeight (H z.1)≤B}
  obtain ⟨t,lo,hi⟩ := exists_nat_pow_near big (by norm_num : (1:ℝ)<2)
  let J (i : Fin (t+1)) := (2:ℝ)^i.val
  let bins (i : Fin (t+1)) := {z∈Y | H z.1≠0 ∧ J i≤Height.mulHeight (H z.1) ∧ Height.mulHeight (H z.1)≤2*J i}
  have bin (i : Fin (t+1)) : CardBound (bins i) ((d*(2*c)*B^(m+4))*r^i.val) := by
    have one : 1≤J i := one_le_pow₀ (by norm_num : (1:ℝ)≤2)
    have small : J i≤B := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (Nat.le_of_lt_succ i.isLt)).trans lo
    let S := {x∈integralBox K (m+3) B | H x≠0 ∧ J i≤Height.mulHeight (H x) ∧ Height.mulHeight (H x)≤2*J i}
    have src : CardBound S (d*B^(m+2)*(J i)^(1-δ)) :=
      (sources L sur Q quad ind B (J i) one small).subset fun x hx ↦ ⟨hx.1,hx.2.1,hx.2.2.2⟩
    let f (x : Vec K (m+3)) := {u∈integralBox K 3 B | H x ⬝ᵥ u+G x=0}
    have per (x : Vec K (m+3)) (mem : x∈S) : CardBound (f x) ((2*c)*B^2/(J i)) := by
      have b := planes (H x) (J i) B mem.2.1 one mem.2.2.1 big (G x)
      have first : B≤B^2/(J i) := (le_div_iff₀ (zero_lt_one.trans_le one)).mpr (by nlinarith [mul_le_mul_of_nonneg_left small bp.le])
      apply b.weaken
      calc _ ≤ c*(B^2/(J i)+B^2/(J i)) := by gcongr
           _ = _ := by ring
    have bound := nested f src (by positivity : 0≤(2*c)*B^2/(J i)) per
    have sub : bins i⊆{z : Vec K (m+3) × Vec K 3 | z.1∈S ∧ z.2∈f z.1} :=
      fun z hz ↦ ⟨⟨hz.1.1,hz.2⟩,hz.1.2⟩
    have div : (J i)^(1-δ)/(J i)=r^i.val := by
      rw [←Real.rpow_one (J i)] at ⊢
      simp only [Real.rpow_one]
      conv_lhs => rhs;rw [← Real.rpow_one (J i)]
      rw [←Real.rpow_sub (zero_lt_one.trans_le one),show 1-δ-1= -δ by ring,
        show J i=(2:ℝ)^i.val from rfl,←Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]
    apply (bound.subset sub).weaken
    rw [←div,show B^(m+4)=B^(m+2)*B^2 from pow_add B (m+2) 2]
    ring_nf
    rfl
  have cover : low⊆⋃ i,bins i := by
    intro z hz
    apply Set.mem_iUnion.mpr
    obtain ⟨hz,nu,bound⟩ := hz
    obtain ⟨j,lj,hj⟩ := exists_nat_pow_near (Height.one_le_mulHeight (H z.1)) (by norm_num : (1:ℝ)<2)
    have jt : j<t+1 := by
      by_contra! ge
      exact hi.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) ge).trans (lj.trans bound))
    exact ⟨⟨j,jt⟩,hz,nu,lj,by simpa [J,pow_succ',mul_comm] using hj.le⟩
  have allfin := Set.finite_iUnion fun i ↦ (bin i).1
  have mass : (∑ i : Fin (t+1),r^i.val)≤1/(1-r) := by
    rw [Fin.sum_univ_eq_sum_range]
    simpa using (geom_sum_Ico_le_of_lt_one (m:=0) (n:=t+1) pr.le sr)
  have saved : CardBound low (D*B^(m+4)) := by
    refine ⟨allfin.subset cover,?_⟩
    calc
      _ ≤ ∑ i,((bins i).ncard:ℝ) := by exact_mod_cast (Set.ncard_le_ncard cover allfin).trans (Set.ncard_iUnion_le_of_fintype bins)
      _ ≤ ∑ i,(d*(2*c)*B^(m+4))*r^i.val := Finset.sum_le_sum fun i _ ↦ (bin i).2
      _ = (d*(2*c)*B^(m+4))*∑ i : Fin (t+1),r^i.val := (Finset.mul_sum ..).symm
      _ ≤ (d*(2*c)*B^(m+4))*(1/(1-r)) := by gcongr
      _ = _ := by dsimp [D];ring
  refine (((centre.union tall).union saved).weaken (le_of_eq (by ring))).subset ?_
  · intro z hz
    by_cases zero : H z.1=0
    · exact Or.inl (Or.inl ⟨hz,(eq _).mp zero⟩)
    rcases le_total B (Height.mulHeight (H z.1)) with h|h
    · exact Or.inl (Or.inr ⟨hz,zero,h⟩)
    · exact Or.inr ⟨hz,zero,h⟩

theorem zeroBox_sharp (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ C>(0:ℝ),∀ (F : Poly K ((m+3)+3)) (B : ℝ),frame F → 1≤B →
      CardBound (zeroBox F B) (C*B^(m+4)) := by
  obtain ⟨C,pc,count⟩ := squareSolutions_sharp K m
  refine ⟨C,pc,?_⟩
  rintro F B ⟨σ,L,Q,G,sur,quad,ind,read⟩ big
  let f (x : Vec K ((m+3)+3)) := (front (n:=3) (x ∘ σ),back (m:=m+3) (x ∘ σ))
  let join (z : Vec K (m+3) × Vec K 3) := Fin.append z.1 z.2 ∘ σ.symm
  have left (x) : join (f x)=x := by
    change Fin.append (front (x ∘ σ)) (back (x ∘ σ)) ∘ σ.symm=x
    rw [show Fin.append (front (n:=3) (x ∘ σ)) (back (m:=m+3) (x ∘ σ))=x ∘ σ from Fin.append_castAdd_natAdd]
    exact funext fun i ↦ congrArg x (σ.apply_symm_apply i)
  have bound := count L sur Q quad ind G B big
  have maps : Set.MapsTo f (zeroBox F B) (solutions (fun y i ↦ eval (L y) (Q i)) G B) := by
    rintro x ⟨hx,zero⟩
    have small {j : ℕ} (b : Fin j → Fin ((m+3)+3)) : x ∘ b∈integralBox K j B :=
      ⟨fun i ↦ hx.1 (b i),fun i ↦ hx.2 (b i)⟩
    refine ⟨small _,small _,?_⟩
    exact (read (f x).1 (f x).2).symm.trans (by change eval (join (f x)) F=0;rwa [left])
  have inj := (Function.LeftInverse.injective left).injOn (s:=zeroBox F B)
  exact ⟨Set.Finite.of_injOn maps inj bound.1,(Nat.cast_le.mpr
    (Set.ncard_le_ncard_of_injOn _ maps inj bound.1)).trans bound.2⟩

/-- All heights over every fixed number field. The constant is uniform
in the two normal linear forms, the three output rows, the residual, the
coordinate positions and every original vertex. -/
theorem allHeights_sharp (K : Type) [Field K] [NumberField K] (m : ℕ) :
    sharp K ((m+3)+3) (fun F _ ↦ frame F) := by
  let e := LinearEquiv.refl K (Vec K ((m+3)+3))
  obtain ⟨R,unit,project⟩ := projectiveBoxInCoordinates e
  obtain ⟨C,pc,count⟩ := zeroBox_sharp K m
  have r := zero_lt_one.trans_le unit
  refine ⟨C*R^(m+4),by positivity,?_⟩
  intro F geo B big shape
  have one : 1≤B := by linarith
  have cut := count F (R*B) shape (one_le_mul_of_one_le_of_one_le unit one)
  have points := project F geo.1 B one
  rw [show linearPullback e.toLinearMap F=F from MvPolynomial.funext fun x ↦ eval_linearPullback _ x F] at points
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr points).trans (cut.2.trans_eq ?_)⟩
  have dim : (((m+3)+3:ℕ):ℝ)-2=(m+4:ℕ) := by push_cast;ring
  rw [dim,add_zero,Real.rpow_natCast,mul_pow,mul_assoc]


end DimensionGrowth.BinaryOutputCoordinates
