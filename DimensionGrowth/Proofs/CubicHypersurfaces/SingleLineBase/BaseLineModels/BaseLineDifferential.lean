/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixQuaternaryLineFibre
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftRanks
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

/-! The normal Jacobian of the six-output system in `Claim.descendedSingularPlane`. Off the base
plane the original seven-coordinate differential is injective. On the
plane each possible rank-one direction has its normal factor determined
by the same one-dimensional output kernel. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- The differential of the complete system of quadrics through the line. -/
def baseLineDifferential (p : Vec k 4) : Vec k 4 →ₗ[k] Vec k 7 where
  toFun t := ![2*p 0*t 0, p 0*t 1+p 1*t 0, 2*p 1*t 1,
    p 0*t 2+p 2*t 0, p 0*t 3+p 3*t 0, p 1*t 2+p 2*t 1, p 1*t 3+p 3*t 1]
  map_add' t u := by funext j; fin_cases j <;> simp <;> ring
  map_smul' a t := by funext j; fin_cases j <;> simp <;> ring

private theorem baseLineDifferential_polarization (p t : Vec k 4) :
    baseLineQuadraticValue (p+t) = baseLineQuadraticValue p+baseLineQuadraticValue t+baseLineDifferential p t := by
  funext i; fin_cases i <;> simp [baseLineQuadraticValue,baseLineDifferential] <;> ring

/-- The differential in quotient coordinates is the actual Jacobian of
the six quadrics, including over odd finite fields. -/
theorem baseLineQuotient_jacobian [NeZero (2:k)] (M : NormalForms k 4 6) (A : Vec k 7 →ₗ[k] Vec k 6)
    (output : ∀ t,M.mapValue t=A (baseLineQuadraticValue t)) (p : Vec k 4) :
    (jacobian M.outputs p).mulVecLin=A.comp (baseLineDifferential p) := by
  apply LinearMap.ext
  intro t
  have expansion := congrArg A (baseLineDifferential_polarization p t)
  rw [map_add,map_add,←output,←output,←output] at expansion
  funext i
  obtain ⟨H,sym,grad,diag⟩ := quadric_gradient (M.quadratic i)
  have deriv : ((jacobian M.outputs p).mulVec t) i=t ⬝ᵥ H *ᵥ p := by
    change (∑ j,eval p (pderiv j (M.outputs i))*t j)=_
    simp_rw [grad]
    change (∑ j,eval p (linForm (H j))*t j)=_
    simp [linForm,dotProduct,mulVec,mul_comm]
  change ((jacobian M.outputs p).mulVec t) i=A (baseLineDifferential p t) i
  rw [deriv]
  have coeff : eval (p+t) (M.outputs i)=eval p (M.outputs i)+eval t (M.outputs i)+A (baseLineDifferential p t) i := congrFun expansion i
  have square := diag (p+t)
  change (p+t) ⬝ᵥ H *ᵥ (p+t)=_ at square
  rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,sym.dotProduct_mulVec_comm (x:=p) (y:=t)] at square
  change (p ⬝ᵥ H *ᵥ p)+(t ⬝ᵥ H *ᵥ p)+((t ⬝ᵥ H *ᵥ p)+(t ⬝ᵥ H *ᵥ t))=_ at square
  have dp : p ⬝ᵥ H *ᵥ p=2*eval p (M.outputs i) := diag p
  have dt : t ⬝ᵥ H *ᵥ t=2*eval t (M.outputs i) := diag t
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  linear_combination square-dp-dt+2*coeff

private theorem baseLineDifferential_injective [NeZero (2:k)] (p : Vec k 4) (off : p 0≠0 ∨ p 1≠0) :
    Function.Injective (baseLineDifferential p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x eq
  rcases off with nz | nz
  · have a : x 0=0 := (mul_eq_zero.mp (congrFun eq 0 : 2*p 0*x 0=0)).resolve_left (mul_ne_zero (NeZero.ne _) nz)
    have b (j : Fin 4) (v : k) (h : p 0*x j+v*x 0=0) : x j=0 :=
      (mul_eq_zero.mp (by simpa [a] using h : p 0*x j=0)).resolve_left nz
    funext j; fin_cases j
    · exact a
    · exact b _ _ (congrFun eq 1)
    · exact b _ _ (congrFun eq 3)
    · exact b _ _ (congrFun eq 4)
  · have a : x 1=0 := (mul_eq_zero.mp (congrFun eq 2 : 2*p 1*x 1=0)).resolve_left (mul_ne_zero (NeZero.ne _) nz)
    have b (j : Fin 4) (v : k) (h : p 1*x j+v*x 1=0) : x j=0 :=
      (mul_eq_zero.mp (by simpa [a] using h : p 1*x j=0)).resolve_left nz
    funext j; fin_cases j
    · exact b _ _ ((add_comm (p 1*x 0) (p 0*x 1)).trans (congrFun eq 1))
    · exact a
    · exact b _ _ (congrFun eq 5)
    · exact b _ _ (congrFun eq 6)

/-- Projection from the kernel line loses at most one of the four
normal Jacobian directions away from the base plane. -/
theorem baseLineQuotient_jacobian_offPlane [NeZero (2:k)] (M : NormalForms k 4 6)
    (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (output : ∀ t,M.mapValue t=A (baseLineQuadraticValue t)) (p : Vec k 4) (off : p 0≠0 ∨ p 1≠0) :
    3≤(jacobian M.outputs p).rank := by
  let D := baseLineDifferential p
  have size : finrank k D.range=4 := (LinearMap.finrank_range_of_inj (baseLineDifferential_injective p off)).trans (by simp)
  have balance := subspace_map_nullity A D.range
  have loss := Submodule.finrank_mono (show D.range ⊓ A.ker ≤ A.ker from inf_le_right)
  rw [←Matrix.finrank_range_mulVecLin,baseLineQuotient_jacobian M A output,LinearMap.range_comp]
  change 3≤finrank k (D.range.map A)
  omega

private def baseLineTransverse (k : Type) [Field k] : Vec k 2 →ₗ[k] Vec k 4 where
  toFun x := ![x 0,x 1,0,0]
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' a x := by funext i; fin_cases i <;> simp

private def baseLineTensor (x z : Vec k 2) : Vec k 7 := baseLineMixedMap (baseLineTransverse k x) z

private def baseLineMixedIndex : Fin 2 → Fin 2 → Fin 7 := ![![3,4],![5,6]]

private theorem baseLineTensor_entry (x z : Vec k 2) (i j : Fin 2) :
    baseLineTensor x z (baseLineMixedIndex i j)=x i*z j := by fin_cases i <;> fin_cases j <;> rfl

private theorem baseLineTensor_ne {x z : Vec k 2} (nx : x≠0) (nz : z≠0) : baseLineTensor x z≠0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  exact fun zero ↦ mul_ne_zero hi hj ((baseLineTensor_entry x z i j).symm.trans (congrFun zero _))

private theorem baseLineTensor_onPlane (z x : Vec k 2) :
    baseLineDifferential (baseLineCoordinates k z) (baseLineTransverse k x)=baseLineTensor x z := by
  funext i; fin_cases i <;> simp [baseLineDifferential,baseLineCoordinates,baseLineTransverse,
    baseLineTensor,baseLineMixedMap,mul_comm]

private theorem baseLineQuotient_lowKernel [NeZero (2:k)] (M : NormalForms k 4 6)
    (A : Vec k 7 →ₗ[k] Vec k 6) (output : ∀ t,M.mapValue t=A (baseLineQuadraticValue t))
    (z : Vec k 2) (low : (jacobian M.outputs (baseLineCoordinates k z)).rank≤1) :
    ∃ x : Vec k 2,x≠0 ∧ baseLineTensor x z∈A.ker := by
  let J := (jacobian M.outputs (baseLineCoordinates k z)).mulVecLin
  let D := J.comp (baseLineTransverse k)
  rw [←finrank_range_mulVecLin] at low
  change finrank k J.range≤1 at low
  have incl : D.range≤J.range := LinearMap.range_comp_le_range _ _
  have rank : finrank k D.range≤1 := (Submodule.finrank_mono incl).trans low
  have nullity := D.finrank_range_add_finrank_ker
  have two : finrank k (Vec k 2)=2 := by simp
  obtain ⟨x,inside,nonzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp
    (show 1≤finrank k D.ker by omega))
  refine ⟨x,nonzero,?_⟩
  change (jacobian M.outputs (baseLineCoordinates k z)).mulVecLin (baseLineTransverse k x)=0 at inside
  rw [baseLineQuotient_jacobian M A output,LinearMap.comp_apply,baseLineTensor_onPlane] at inside
  exact inside

private theorem baseLineTensor_ray {x z y w : Vec k 2} (ny : y≠0) {a : k}
    (eq : a • baseLineTensor x z=baseLineTensor y w) : w∈k ∙ z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ny
  have nz : y i≠0 := hi
  refine Submodule.mem_span_singleton.mpr ⟨a*x i/y i,funext fun j ↦ ?_⟩
  have read := congrFun eq (baseLineMixedIndex i j)
  change a*baseLineTensor x z _=baseLineTensor y w _ at read
  rw [baseLineTensor_entry,baseLineTensor_entry] at read
  change a*x i/y i*z j=w j
  field_simp
  linear_combination read

/-- All normal shifts of Jacobian rank at most one are contained in one
vector line over the presenting field, including when the origin is the
only such shift. -/
theorem baseLineQuotient_lowJacobian_line [NeZero (2:k)] (M : NormalForms k 4 6)
    (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (output : ∀ t,M.mapValue t=A (baseLineQuadraticValue t)) :
    ∃ z : Vec k 2, ∀ p : Vec k 4,(jacobian M.outputs p).rank≤1 → p∈k ∙ baseLineCoordinates k z := by
  have plane (p : Vec k 4) (low : (jacobian M.outputs p).rank≤1) : ∃ w,p=baseLineCoordinates k w := by
    have on : ¬ (p 0≠0 ∨ p 1≠0) := fun off ↦ (not_le_of_gt (by decide : 1<3))
      ((baseLineQuotient_jacobian_offPlane M A one output p off).trans low)
    push Not at on
    refine ⟨![p 2,p 3],funext fun j ↦ ?_⟩
    fin_cases j <;> simp [baseLineCoordinates,on.1,on.2]
  by_cases has : ∃ z : Vec k 2,z≠0 ∧ (jacobian M.outputs (baseLineCoordinates k z)).rank≤1
  · obtain ⟨z,nz,low⟩ := has
    obtain ⟨x,nx,killed⟩ := baseLineQuotient_lowKernel M A output z low
    have ker : k ∙ baseLineTensor x z=A.ker := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem ..).mpr killed) (by rw [one,finrank_span_singleton (baseLineTensor_ne nx nz)])
    refine ⟨z,fun p hp ↦ ?_⟩
    obtain ⟨w,rfl⟩ := plane p hp
    obtain ⟨y,ny,ky⟩ := baseLineQuotient_lowKernel M A output w hp
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (ker ▸ ky)
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (baseLineTensor_ray ny eq)
    exact Submodule.mem_span_singleton.mpr ⟨s,((baseLineCoordinates k).map_smul s z).symm.trans (congrArg _ hs)⟩
  · refine ⟨0,fun p hp ↦ ?_⟩
    obtain ⟨w,rfl⟩ := plane p hp
    have zero : w=0 := by by_contra nz;exact has ⟨w,nz,hp⟩
    simp [zero]

/-- The rank-one displacement condition on the four normal coordinates
therefore has geometric codimension at least three. -/
theorem baseLineQuotient_lowJacobian_codim [Infinite k] [NeZero (2:k)] (M : NormalForms k 4 6)
    (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (output : ∀ t,M.mapValue t=A (baseLineQuadraticValue t)) :
    codimAtLeast {p : Vec k 4 | (jacobian M.outputs p).rank≤1} 3 := by
  obtain ⟨z,cover⟩ := baseLineQuotient_lowJacobian_line M A one output
  have dim := affineDim_mono (show {p : Vec k 4 | (jacobian M.outputs p).rank≤1} ⊆
    (k ∙ baseLineCoordinates k z : Set (Vec k 4)) from cover)
  rw [subspace_affineDim] at dim
  have rank : finrank k (k ∙ baseLineCoordinates k z)≤1 := (finrank_span_le_card _).trans (by simp)
  exact Or.inr ⟨by decide,dim.trans (by exact_mod_cast rank)⟩

private theorem baseLineQuotient_lossOfRank [NeZero (2:k)] (M : NormalForms k 4 6)
    (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (output : ∀ t,M.mapValue t=A (baseLineQuadraticValue t)) (p : Vec k 4) (off : p 0≠0 ∨ p 1≠0)
    (loss : (jacobian M.outputs p).rank<4) : A.ker≤(baseLineDifferential p).range := by
  let D := baseLineDifferential p
  have dim : finrank k D.range=4 := (LinearMap.finrank_range_of_inj (baseLineDifferential_injective p off)).trans (by simp)
  rw [←Matrix.finrank_range_mulVecLin,baseLineQuotient_jacobian M A output,LinearMap.range_comp] at loss
  have nullity := subspace_map_nullity A D.range
  have eq : D.range ⊓ A.ker=A.ker := Submodule.eq_of_le_of_finrank_le inf_le_right (by
    change finrank k (D.range.map A)<4 at loss
    omega)
  exact eq ▸ inf_le_left

/-- At least one of the three fixed transverse parameters (1,0), (0,1)
and (1,1), with both base-line coordinates zero, has full normal
Jacobian rank. This test also works over every odd residue field. -/
theorem baseLineQuotient_jacobian_full [NeZero (2:k)] (M : NormalForms k 4 6)
    (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (output : ∀ t,M.mapValue t=A (baseLineQuadraticValue t)) :
    ∃ p∈({![1,0,0,0],![0,1,0,0],![1,1,0,0]} : Set (Vec k 4)),(jacobian M.outputs p).rank=4 := by
  classical
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp one.ge)
  by_contra! none
  let p : Vec k 4 := ![1,0,0,0]
  let q : Vec k 4 := ![0,1,0,0]
  let r : Vec k 4 := ![1,1,0,0]
  have lift (u : Vec k 4) (mark : u∈({p,q,r} : Set _)) (off : u 0≠0 ∨ u 1≠0) :
      ∃ t,baseLineDifferential u t=v := by
    have le : (jacobian M.outputs u).rank≤4 := (jacobian M.outputs u).rank_le_card_width.trans_eq (Fintype.card_fin _)
    exact baseLineQuotient_lossOfRank M A one output u off (lt_of_le_of_ne le (none u mark)) hv
  obtain ⟨x,ex⟩ := lift p (by simp) (Or.inl one_ne_zero)
  obtain ⟨y,ey⟩ := lift q (by simp) (Or.inr one_ne_zero)
  obtain ⟨w,ew⟩ := lift r (by simp) (Or.inl one_ne_zero)
  have hx : v 2=0 ∧ v 5=0 ∧ v 6=0 := by
    rw [←ex]; simp [p,baseLineDifferential]
  have hy : v 0=0 ∧ v 3=0 ∧ v 4=0 := by
    rw [←ey]; simp [q,baseLineDifferential]
  have a : 2*w 0=0 := by simpa [r,baseLineDifferential] using (congrFun ew 0).trans hy.1
  have b : 2*w 1=0 := by simpa [r,baseLineDifferential] using (congrFun ew 2).trans hx.1
  have hz : v 1=0 := by
    rw [←ew]
    simp [r,baseLineDifferential,(mul_eq_zero.mp a).resolve_left (NeZero.ne _),
      (mul_eq_zero.mp b).resolve_left (NeZero.ne _)]
  apply nv
  funext j
  fin_cases j
  · exact hy.1
  · exact hz
  · exact hx.1
  · exact hy.2.1
  · exact hy.2.2
  · exact hx.2.1
  · exact hx.2.2

/-- At a rank-one parameter the kernel contains the whole translate of
the base plane by a fixed nonzero transverse vector. These are the test
points for the restriction of the opposite-scalar quadratic. -/
theorem baseLineQuotient_lowJacobian_slice [NeZero (2:k)] (M : NormalForms k 4 6)
    (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (output : ∀ t,M.mapValue t=A (baseLineQuadraticValue t)) (p : Vec k 4)
    (low : (jacobian M.outputs p).rank≤1) :
    ∃ x : Vec k 2,x≠0 ∧ ∀ z : Vec k 2,![x 0,x 1,z 0,z 1]∈(jacobian M.outputs p).mulVecLin.ker := by
  obtain ⟨v,all⟩ := baseLineQuotient_lowJacobian_line M A one output
  obtain ⟨s,eq⟩ := Submodule.mem_span_singleton.mp (all p low)
  let w := s • v
  have coord : baseLineCoordinates k w=p := ((baseLineCoordinates k).map_smul s v).trans eq
  obtain ⟨x,nx,hx⟩ := baseLineQuotient_lowKernel M A output w (by rwa [coord])
  refine ⟨x,nx,fun z ↦ ?_⟩
  rw [baseLineQuotient_jacobian M A output,LinearMap.mem_ker,LinearMap.comp_apply,←coord]
  have same : baseLineDifferential (baseLineCoordinates k w) ![x 0,x 1,z 0,z 1]=baseLineTensor x w := by
    funext i; fin_cases i <;> simp [baseLineDifferential,baseLineCoordinates,baseLineTensor,baseLineMixedMap,
      baseLineTransverse,mul_comm]
  rw [same]
  exact hx

end DimensionGrowth
