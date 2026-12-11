/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricRulingProjection
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineShiftRanks
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-! A nonempty actual endpoint fibre on an independent quadric ruling
constructs the ordinary chart. The mixed linear form is recovered from
the displacement differential, with no prior rank assumption. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineOrdinaryRuling.SquareProjection
variable {k : Type} [Field k] {M : NormalForms k 4 4} (B : SquareProjection M)

private theorem coordinates {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (two : finrank k V=2) (f : V →ₗ[k] k) (nf : f≠0) :
    ∃ E : Vec k 2 ≃ₗ[k] V,∀ x,f (E x)=x 0 := by
  obtain ⟨a,unit⟩ := (LinearMap.surjective_iff_ne_zero.mpr nf) 1
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero nf
  obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp (show 1≤finrank k f.ker by omega))
  let T := Fintype.linearCombination k ![a,w]
  have val (x : Vec k 2) : T x=x 0 • a+x 1 • w := by simp [T,Fintype.linearCombination_apply,Fin.sum_univ_two]
  have first (x : Vec k 2) : f (T x)=x 0 := by simp [val,map_add,map_smul,unit,show f w=0 from hw]
  have inj : Function.Injective T := by
    intro x y eq
    have h := (first x).symm.trans ((congrArg f eq).trans (first y))
    rw [val,val,h] at eq
    have w := smul_left_injective k nw (add_left_cancel eq)
    funext i
    fin_cases i <;> assumption
  exact ⟨LinearEquiv.ofBijective T ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_fin_fun,two])).mp inj⟩,first⟩

private theorem increment [NeZero (2:k)] (p : Vec k 4) (l : k) (u : B.P.ker) :
    M.mapValue (l • p+u.val)=l^2 • M.mapValue p+l • (jacobian M.outputs p).mulVecLin u.val := by
  funext i
  change eval (l • p+u.val) (M.outputs i)=l^2*M.mapValue p i+l*((jacobian M.outputs p).row i ⬝ᵥ u.val)
  rw [add_comm,quadric_normalIncrement (M.quadratic i),show eval u.val (M.outputs i)=0 from congrFun (B.base _ u.property) i,
    (M.quadratic i).eval_smul,mulVec_smul,smul_dotProduct,M.jacobian_quadric_row]
  change 0+l*_+l^2*eval p (M.outputs i)=l^2*eval p (M.outputs i)+l*_
  ring

/-- Nonemptiness of the actual fibre forces a nonzero mixed coefficient.
Its normalization gives the chart on the whole fibre, for each displacement
and independent target frequency on the ruling. -/
theorem endpoint_chart [NeZero (2:k)] {p v : Vec k 4} (np : B.P p≠0) {μ : k}
    (freq : B.R v=μ • B.R (M.mapValue p)) (ind : v∉k ∙ M.mapValue p)
    (point : (twoEndpointFiber M p v).Nonempty) :
    ∃ c : Chart M,c.displacement=p ∧ c.J ![μ,1]=v ∧
      ∀ z∈twoEndpointFiber M p v,front (n:=2) z∈LinearMap.range c.A := by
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
  let L := (jacobian M.outputs p).mulVecLin.comp B.P.ker.subtype
  have crossed (u : B.P.ker) : B.R (L u)=0 := by
    have h := congrArg B.R (B.increment p 1 u)
    simp only [one_smul,one_pow,map_add,B.read,show B.P u.val=0 from u.property,add_zero] at h
    change binarySquare (B.P p)=binarySquare (B.P p)+B.R (L u) at h
    simpa using h.symm
  have rk := B.R.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr B.ontoR,finrank_top,finrank_fin_fun,finrank_fin_fun] at rk
  have one : finrank k B.R.ker=1 := by omega
  let E : B.R.ker := ⟨e,er⟩
  have eNZ : E≠0 := fun h ↦ ne (congrArg Subtype.val h)
  obtain ⟨i,ni⟩ := Function.ne_iff.mp ne
  change e i≠0 at ni
  let f : B.P.ker →ₗ[k] k := (e i)⁻¹ • ((LinearMap.proj i).comp L)
  have mixed (u : B.P.ker) : L u=f u • e := by
    obtain ⟨s,hs⟩ := (finrank_eq_one_iff_of_ne_zero' E eNZ).mp one ⟨L u,crossed u⟩
    have eq : s • e=L u := congrArg Subtype.val hs
    have value : f u=s := by
      change (e i)⁻¹*L u i=s
      rw [←eq,Pi.smul_apply,smul_eq_mul]
      field_simp
    rw [value,eq]
  have represent {t : Vec k 4} {l : k} (eq : B.P t=l • B.P p) :
      ∃ u : B.P.ker,t=l • p+u.val := by
    refine ⟨⟨t-l • p,by simp [LinearMap.mem_ker,eq]⟩,?_⟩
    dsimp
    abel
  have nf : f≠0 := by
    intro zero
    obtain ⟨z,hz⟩ := point
    obtain ⟨l,lx⟩ := B.endpoint_direction np freq hz
    obtain ⟨u,ut⟩ := represent lx
    have next : front (n:=2) z+p=(l+1) • p+u.val := by rw [ut,add_smul,one_smul];abel
    have flat (j : k) : M.mapValue (j • p+u.val)=j^2 • H := by
      rw [B.increment,show (jacobian M.outputs p).mulVecLin u.val=L u from rfl,mixed,zero]
      simp [H]
    have bad := hz.2.2.2
    rw [next,ut,flat,flat,smul_smul,smul_smul,←add_smul] at bad
    exact ind (Submodule.mem_span_singleton.mpr ⟨-_,by rw [neg_smul,bad,neg_neg]⟩)
  have pk := B.P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr B.ontoP,finrank_top,finrank_fin_fun,finrank_fin_fun] at pk
  obtain ⟨T,tr⟩ := coordinates (show finrank k B.P.ker=2 by omega) f nf
  let tail : Vec k 3 →ₗ[k] Vec k 2 := LinearMap.funLeft k k Fin.succ
  let A : Vec k 3 →ₗ[k] Vec k 4 := (LinearMap.proj 0).smulRight p+B.P.ker.subtype.comp (T.toLinearMap.comp tail)
  have av (x : Vec k 3) : A x=x 0 • p+(T (tail x)).val := rfl
  have ai : Function.Injective A := by
    intro x y eq
    have h := congrArg B.P eq
    simp only [av,map_add,map_smul,show B.P (T (tail x)).val=0 from (T _).property,show B.P (T (tail y)).val=0 from (T _).property,add_zero] at h
    have fst := smul_left_injective k np h
    rw [av,av,fst] at eq
    have snd := T.injective (Subtype.ext (add_left_cancel eq))
    funext i
    cases i using Fin.cases with
    | zero => exact fst
    | succ j => exact congrFun snd j
  let c : Chart M := ⟨A,J,ai,ji,fun x ↦ by
    rw [av,B.increment,show (jacobian M.outputs p).mulVecLin (T (tail x)).val=L (T (tail x)) from rfl,mixed,tr,jval,smul_smul]
    rfl⟩
  have disp : c.displacement=p := by
    change A ![1,0,0]=_
    rw [av,show tail ![1,0,0]=0 by funext i;fin_cases i <;> rfl,map_zero]
    simp
  refine ⟨c,disp,?_,?_⟩
  · change J ![μ,1]=v
    rw [jval]
    change μ • H+(1:k) • (v-μ • H)=v
    rw [one_smul];abel
  intro z hz
  obtain ⟨l,lx⟩ := B.endpoint_direction np freq hz
  obtain ⟨u,ut⟩ := represent lx
  let y := T.symm u
  refine ⟨Fin.cons l y,?_⟩
  change A (Fin.cons l y)=_
  rw [av,show tail (Fin.cons l y)=y from rfl,show T y=u from T.apply_symm_apply _,ut]
  rfl

end DimensionGrowth.SingleLineOrdinaryRuling.SquareProjection
