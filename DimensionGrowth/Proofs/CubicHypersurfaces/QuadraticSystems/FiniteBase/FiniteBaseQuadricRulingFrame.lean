/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseQuadricRulingSpan
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricRulingProjection
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.ZeroCentreFiniteBase
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreCentrePencil

/-! The original binary square block and the remaining output of a finite
base model give the scalar ruling chart at every independent cone frequency. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.FiniteBaseQuadricRuling
open SingleLineOrdinaryRuling
variable {k : Type} [Field k] {M : NormalForms k 4 4}

/-- The quotient maps reading the complete square block in the
original normal and output coordinates. -/
structure SquareBlock (M : NormalForms k 4 4) where
  P : Vec k 4 →ₗ[k] Vec k 2
  R : Vec k 4 →ₗ[k] Vec k 3
  ontoP : Function.Surjective P
  ontoR : Function.Surjective R
  read : ∀ x,R (M.mapValue x)=binarySquare (P x)

namespace SquareBlock
variable (B : SquareBlock M)

private theorem direction {p v : Vec k 4} (np : B.P p≠0) {μ : k}
    (freq : B.R v=μ • B.R (M.mapValue p)) {z : Vec k (4+2)} (hz : z∈twoEndpointFiber M p v) :
    ∃ l : k,B.P (front (n:=2) z)=l • B.P p := by
  let P := B.P p
  let X := B.P (front (n:=2) z)
  let b := back (m:=4) z 0
  let r := back (m:=4) z 1
  have sum : b+r≠0 := right_ne_zero_of_mul hz.1
  have eq := congrArg B.R hz.2.2.2
  simp only [map_add,map_smul,map_neg,freq,B.read] at eq
  change b • binarySquare X+r • binarySquare (X+P)= -(μ • binarySquare P) at eq
  have h₀ := congrFun eq 0
  have h₁ := congrFun eq 1
  have h₂ := congrFun eq 2
  dsimp [binarySquare] at h₀ h₁ h₂
  have det : (b+r)*(P 0*X 1-P 1*X 0)^2=0 := by
    linear_combination (P 1)^2*h₀-2*(P 0)*(P 1)*h₁+(P 0)^2*h₂
  exact binary_multiple np ((pow_eq_zero_iff (by decide : 2≠0)).mp ((mul_eq_zero.mp det).resolve_left sum))

/-- The complementary quadratic is nonzero since otherwise the full
binary kernel would lie in the affine zero fibre of a finite base. -/
theorem chart [IsAlgClosed k] [NeZero (2:k)] (finite : M.base.Finite) {p v : Vec k 4} (np : B.P p≠0)
    {μ : k} (freq : B.R v=μ • B.R (M.mapValue p)) (ind : v∉k ∙ M.mapValue p) :
    ∃ c : RulingChart M,c.displacement=p ∧ c.J ![μ,1]=v ∧
      ∀ z∈twoEndpointFiber M p v,front (n:=2) z∈c.A.range := by
  let H := M.mapValue p
  let e := v-μ • H
  have ne : e≠0 := fun h ↦ ind (Submodule.mem_span_singleton.mpr ⟨μ,(sub_eq_zero.mp h).symm⟩)
  have er : B.R e=0 := by simp [e,H,freq]
  have rh : B.R H≠0 := by rw [show H=M.mapValue p from rfl,B.read];exact fun h ↦ np (binarySquare_eq_zero.mp h)
  let J := Fintype.linearCombination k ![H,e]
  have jval (t : Vec k 2) : J t=t 0 • H+t 1 • e := by simp [J,Fintype.linearCombination_apply,Fin.sum_univ_two]
  have ji : Function.Injective J := by
    intro x y eq
    have rr := congrArg B.R eq
    rw [jval,jval,map_add,map_add,map_smul,map_smul,map_smul,map_smul,er,smul_zero,smul_zero,add_zero,add_zero] at rr
    have fst := smul_left_injective k rh rr
    rw [jval,jval,fst] at eq
    have snd := smul_left_injective k ne (add_left_cancel eq)
    funext i
    fin_cases i <;> assumption
  have rk := B.R.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr B.ontoR,finrank_top,finrank_fin_fun,finrank_fin_fun] at rk
  have one : finrank k B.R.ker=1 := by omega
  let E : B.R.ker := ⟨e,er⟩
  have eNZ : E≠0 := fun h ↦ ne (congrArg Subtype.val h)
  obtain ⟨i,ni⟩ := Function.ne_iff.mp ne
  change e i≠0 at ni
  have scalar (w : Vec k 4) (kill : B.R w=0) : w=((e i)⁻¹*w i) • e := by
    obtain ⟨s,hs⟩ := (finrank_eq_one_iff_of_ne_zero' E eNZ).mp one ⟨w,kill⟩
    have eq : s • e=w := congrArg Subtype.val hs
    have value : (e i)⁻¹*w i=s := by rw [←eq,Pi.smul_apply,smul_eq_mul];field_simp
    rw [value,eq]
  have pk := B.P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr B.ontoP,finrank_top,finrank_fin_fun,finrank_fin_fun] at pk
  have two : finrank k B.P.ker=2 := by omega
  let T := (finBasisOfFinrankEq k B.P.ker two).equivFun.symm
  let Z := B.P.ker.subtype.comp T.toLinearMap
  have zero (z : Vec k 2) : B.P (Z z)=0 := (T z).property
  let tail : Vec k 3 →ₗ[k] Vec k 2 := LinearMap.funLeft k k Fin.succ
  let A : Vec k 3 →ₗ[k] Vec k 4 := (LinearMap.proj 0).smulRight p+Z.comp tail
  have av (x : Vec k 3) : A x=x 0 • p+Z (tail x) := rfl
  have ai : Function.Injective A := by
    intro x y eq
    have h := congrArg B.P eq
    simp only [av,map_add,map_smul,zero,add_zero] at h
    have fst := smul_left_injective k np h
    rw [av,av,fst] at eq
    have snd := T.injective (Subtype.ext (add_left_cancel eq))
    funext i
    cases i using Fin.cases with
    | zero => exact fst
    | succ j => exact congrFun snd j
  let N := (jacobian M.outputs p).mulVecLin.comp Z
  let Q := C (e i)⁻¹*linearPullback Z (M.outputs i)
  let L := C (e i)⁻¹*linearPullback N (X i)
  have qval (z) : eval z Q=(e i)⁻¹*M.mapValue (Z z) i := by simp [Q,eval_linearPullback,NormalForms.mapValue]
  have lval (z) : eval z L=(e i)⁻¹*N z i := by simp [L,eval_linearPullback]
  have nq : Q≠0 := by
    intro vanish
    have sub : (B.P.ker : Set (Vec k 4))⊆M.fiber 0 := by
      intro w hw
      obtain ⟨z,hz⟩ := T.surjective ⟨w,hw⟩
      have zw : Z z=w := congrArg Subtype.val hz
      have kill : B.R (M.mapValue w)=0 := by rw [B.read,show B.P w=0 from hw];exact binarySquare_eq_zero.mpr rfl
      change M.mapValue w=0
      rw [scalar _ kill,←zw,←qval,vanish,map_zero,zero_smul]
    have bad := (affineDim_mono sub).trans (affineDim_le_of_dimAtMost (normalForms_finiteBase_zeroFiber_dimAtMost M finite))
    rw [subspace_affineDim,two] at bad
    exact (by decide : ¬(2:WithBot ℕ∞)≤1) bad
  have values (x : Vec k 3) : M.mapValue (A x)=J ![(x 0)^2,x 0*eval (Fin.tail x) L+eval (Fin.tail x) Q] := by
    let z := tail x
    let l := x 0
    have ax : A x=l • p+Z z := av x
    have kill : B.R (M.mapValue (A x)-l^2 • H)=0 := by
      rw [map_sub,map_smul,B.read,show H=M.mapValue p from rfl,B.read,ax,map_add,map_smul,zero,add_zero,sub_eq_zero]
      funext j
      fin_cases j <;> simp [binarySquare] <;> ring
    have coord : (M.mapValue (A x)-l^2 • H) i=l*N z i+M.mapValue (Z z) i := by
      change eval (A x) (M.outputs i)-l^2*(eval p (M.outputs i))=l*((jacobian M.outputs p).row i ⬝ᵥ Z z)+eval (Z z) (M.outputs i)
      rw [ax,add_comm (l • p),quadric_normalIncrement (M.quadratic i),(M.quadratic i).eval_smul,mulVec_smul,smul_dotProduct,M.jacobian_quadric_row]
      ring
    have expr := scalar _ kill
    rw [coord,show (e i)⁻¹*(l*N z i+M.mapValue (Z z) i)=l*eval z L+eval z Q by rw [qval,lval];ring] at expr
    rw [jval]
    change M.mapValue (A x)=l^2 • H+(l*eval z L+eval z Q) • e
    rw [←expr];abel
  let c : RulingChart M := ⟨A,J,ai,ji,L,Q,(homogeneous_linearPullback N (isHomogeneous_X k i)).C_mul _,
    (homogeneous_linearPullback Z (M.quadratic i)).C_mul _,nq,values⟩
  have disp : c.displacement=p := by
    change A ![1,0,0]=_
    rw [av,show tail ![1,0,0]=0 by funext j;fin_cases j <;> rfl,map_zero]
    simp
  refine ⟨c,disp,?_,?_⟩
  · change J ![μ,1]=v
    rw [jval]
    change μ • H+(1:k) • (v-μ • H)=v
    rw [one_smul];abel
  intro z hz
  obtain ⟨l,lx⟩ := B.direction np freq hz
  let t := front (n:=2) z
  let u : B.P.ker := ⟨t-l • p,by simp [LinearMap.mem_ker,t,lx]⟩
  let y := T.symm u
  exact ⟨Fin.cons l y,by
    change A (Fin.cons l y)=t
    rw [av,show tail (Fin.cons l y)=y from rfl,show Z y=u.val from congrArg Subtype.val (T.apply_symm_apply _)]
    change l • p+(t-l • p)=t
    abel⟩

/-- Four independent directions on each actual top component,
uniformly in the fourth original quadratic and both displacements. -/
theorem topComponent_fourDirections [IsAlgClosed k] [NeZero (2:k)] (finite : M.base.Finite) {p v : Vec k 4}
    (np : B.P p≠0) {μ : k} (freq : B.R v=μ • B.R (M.mapValue p)) (ind : v∉k ∙ M.mapValue p)
    (C : Set (Vec k 6)) (dim : affineDim (twoEndpointFiber M p v)=3) (top : topComponent (twoEndpointFiber M p v) C 3) :
    4≤finrank k (outputDirections (segreEndpointCoefficients M p) C) := by
  obtain ⟨c,disp,out,on⟩ := B.chart finite np freq ind
  subst p v
  exact c.topComponent_fourDirections μ 1 one_ne_zero on C dim top

end SquareBlock
end DimensionGrowth.FiniteBaseQuadricRuling
