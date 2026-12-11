/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollEndpointPencils
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineOrdinaryRulingSpan

/-! On the projected cubic scroll the actual normal three-plane in the
ordinary ruling chart is exactly the inverse image of a binary line. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineCubicScroll.Frame
variable {k : Type} [Field k] {M : NormalForms k 4 4} (D : Frame M)

def baseCoordinate : Vec k 4 →ₗ[k] Vec k 2 :=
  (LinearMap.pi (![LinearMap.proj (1:Fin 4),LinearMap.proj (2:Fin 4)] : Fin 2 → Dual k (Vec k 4))).comp D.source.toLinearMap

theorem baseCoordinate_val (t : Vec k 4) : D.baseCoordinate t=binaryPart (D.source t) := by
  funext i;fin_cases i <;> rfl

/-- A nonzero binary displacement gives a chart even on a ruling where the
horizontal quadratic vanishes. Its mixed output is never contracted. -/
theorem ordinaryChart (p : Vec k 4) (np : D.baseCoordinate p≠0) :
    ∃ c : SingleLineOrdinaryRuling.Chart M,c.displacement=p ∧
      (∀ t,t∈c.A.range ↔ D.baseCoordinate t∈k ∙ D.baseCoordinate p) ∧
      c.J.range=(D.rulingMap (D.baseCoordinate p)).range := by
  let x := D.baseCoordinate p
  let z := D.source p 3
  let n₀ := D.source.symm (Pi.single 0 1)
  let n₃ := D.source.symm (Pi.single 3 1)
  let A := Fintype.linearCombination k (![p,n₃,n₀] : Fin 3 → Vec k 4)
  let J := (D.rulingMap x).comp (LinearMap.pi (![LinearMap.proj (0:Fin 2),
    z • LinearMap.proj (0:Fin 2)+LinearMap.proj 1] : Fin 2 → Dual k (Vec k 2)))
  have av (l : Vec k 3) : A l=l 0 • p+l 1 • n₃+l 2 • n₀ := by
    simp [A,Fintype.linearCombination_apply,Fin.sum_univ_three,add_assoc]
  have sourceA (l : Vec k 3) : D.source (A l)=l 0 • D.source p+l 1 • Pi.single 3 1+l 2 • Pi.single 0 1 := by
    rw [av,map_add,map_add,map_smul,map_smul,map_smul,D.source.apply_symm_apply,D.source.apply_symm_apply]
  have xA (l : Vec k 3) : binaryPart (D.source (A l))=l 0 • x := by
    rw [sourceA];funext i;fin_cases i <;> simp [binaryPart,x,baseCoordinate]
  have zA (l : Vec k 3) : D.source (A l) 3=l 0*z+l 1 := by simp [sourceA,z]
  have wA (l : Vec k 3) : D.source (A l) 0=l 0*D.source p 0+l 2 := by simp [sourceA]
  have read (u : Vec k 2) : J u=D.rulingMap x ![u 0,z*u 0+u 1] := by
    apply congrArg (D.rulingMap x);funext i;fin_cases i <;> rfl
  have rule := D.rulingMap_injective x np
  have inj : Function.Injective A := by
    intro u v eq
    have same : u 0=v 0 := smul_left_injective k np ((xA u).symm.trans ((congrArg (fun t ↦ binaryPart (D.source t)) eq).trans (xA v)))
    have b := congrArg (fun t ↦ D.source t 3) eq
    have c := congrArg (fun t ↦ D.source t 0) eq
    simp only [zA,same,add_right_inj] at b
    simp only [wA,same,add_right_inj] at c
    funext i;fin_cases i <;> assumption
  have ji : Function.Injective J := by
    intro u v eq
    rw [read,read] at eq
    have same := rule eq
    have a : u 0=v 0 := congrFun same 0
    have b : z*u 0+u 1=z*v 0+v 1 := congrFun same 1
    rw [a,add_right_inj] at b
    funext i;fin_cases i <;> assumption
  let c : SingleLineOrdinaryRuling.Chart M := ⟨A,J,inj,ji,fun l ↦ by
    apply D.output.injective
    rw [D.values,xA,zA,moment_smul,map_smul,map_smul,read,D.rulingMap_val]
    refine Prod.ext ?_ ?_
    · rfl
    change (l 0)^2 • D.h (binaryMomentValue x)+(l 0*z+l 1) • l 0 • x=
      (l 0)^2 • D.h (binaryMomentValue x)+(z*l 0^2+l 0*l 1) • x
    rw [smul_smul,show (l 0*z+l 1)*l 0=z*l 0^2+l 0*l 1 by ring]⟩
  have disp : c.displacement=p := by change A ![1,0,0]=_;rw [av];simp
  refine ⟨c,disp,fun t ↦ ?_,?_⟩
  · constructor
    · rintro ⟨l,rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨l 0,(xA l).symm.trans (D.baseCoordinate_val _).symm⟩
    intro inside
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp inside
    let u := D.source t 3-a*z
    let w := D.source t 0-a*D.source p 0
    refine ⟨![a,u,w],D.source.injective ?_⟩
    have h₀ := congrFun ha 0
    have h₁ := congrFun ha 1
    rw [sourceA];funext i;fin_cases i
    · change a*D.source p 0+u*0+w*1=D.source t 0;dsimp only [w];ring
    · change a*D.source p 1+u*0+w*0=D.source t 1;simpa [baseCoordinate_val,binaryPart] using h₀
    · change a*D.source p 2+u*0+w*0=D.source t 2;simpa [baseCoordinate_val,binaryPart] using h₁
    · change a*D.source p 3+u*1+w*0=D.source t 3;dsimp only [u,z];ring
  · change J.range=(D.rulingMap x).range
    apply le_antisymm (LinearMap.range_comp_le_range ..)
    rintro _ ⟨v,rfl⟩
    refine ⟨![v 0,v 1-z*v 0],?_⟩
    rw [read]
    apply congrArg (D.rulingMap x)
    funext i;fin_cases i
    · rfl
    · change z*v 0+(v 1-z*v 0)=v 1;ring

/-- The original top Fourier component has the four independent directions
required by the single-line count with surface image on each retained subset in the ordinary binary chart. -/
theorem ordinary_fourDirections [Infinite k] (two : (2:k)≠0) (three : (3:k)≠0) (p v : Vec k 4)
    (np : D.baseCoordinate p≠0) (on : v∈(D.rulingMap (D.baseCoordinate p)).range)
    (ind : v∉k ∙ M.mapValue p) (S C : Set (Vec k (4+2))) (inside : S⊆twoEndpointFiber M p v)
    (dir : ∀ t∈S,D.baseCoordinate (front (n:=2) t)∈k ∙ D.baseCoordinate p) (top : topComponent S C 3) :
    4≤finrank k (outputDirections (segreEndpointCoefficients M p) C) := by
  obtain ⟨c,disp,source,range⟩ := D.ordinaryChart p np
  obtain ⟨u,uv⟩ := (range.symm ▸ on : v∈c.J.range)
  have first : c.J ![1,0]=M.mapValue p := by
    rw [←disp,SingleLineOrdinaryRuling.Chart.displacement,c.formula];simp
  have ne : u 1≠0 := by
    intro zero
    apply ind
    refine Submodule.mem_span_singleton.mpr ⟨u 0,?_⟩
    rw [←first,←map_smul,←uv]
    apply congrArg c.J
    funext i;fin_cases i <;> simp [zero]
  have val : c.J ![u 0,u 1]=v := by rwa [show ![u 0,u 1]=u by funext i;fin_cases i <;> rfl]
  rw [←disp]
  exact c.topComponent_fourDirections two three ne S C (disp ▸ val ▸ inside)
    (fun z hz ↦ (source _).mpr (dir z hz)) top

end DimensionGrowth.SingleLineCubicScroll.Frame
