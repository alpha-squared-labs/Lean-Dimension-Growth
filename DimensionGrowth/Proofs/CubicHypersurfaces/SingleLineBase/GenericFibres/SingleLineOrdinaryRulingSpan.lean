/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineOrdinaryRulingChart

/-! Four independent directions in the original endpoint coefficient map on
each three-dimensional ordinary ruling in the single-line count with surface image. -/
@[expose] public noncomputable section
open Module
namespace DimensionGrowth.SingleLineOrdinaryRuling.Chart
variable {k : Type} [Field k] {M : NormalForms k 4 4} (c : Chart M)

private def headMap (μ η : k) : Vec k 4 →ₗ[k] Vec k 2 :=
  LinearMap.pi ![(-μ) • LinearMap.proj 0+η • LinearMap.proj 3,
    (-μ) • LinearMap.proj 1+η • LinearMap.proj 0]

private def tailMap : Vec k 4 →ₗ[k] Vec k 3 := LinearMap.funLeft k k ![0,1,2]

private def directionMap (μ η : k) : Vec k 4 →ₗ[k] Vec k (4+4) where
  toFun x := Fin.append (c.J (headMap μ η x)) (c.A (tailMap x))
  map_add' x y := by
    funext i
    cases i using Fin.addCases with
    | left j => simp only [map_add,Pi.add_apply,Fin.append_left]
    | right j => simp only [map_add,Pi.add_apply,Fin.append_right]
  map_smul' a x := by
    funext i
    cases i using Fin.addCases with
    | left j => simp only [map_smul,Pi.smul_apply,Fin.append_left];rfl
    | right j => simp only [map_smul,Pi.smul_apply,Fin.append_right];rfl

private theorem directionMap_injective (μ η : k) (ne : η≠0) : Function.Injective (c.directionMap μ η) := by
  intro x y eq
  have fst := c.output_injective (show c.J (headMap μ η x)=c.J (headMap μ η y) from
    funext fun i ↦ by simpa only [directionMap,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_left] using congrFun eq (i.castAdd 4))
  have snd := c.normal_injective (show c.A (tailMap x)=c.A (tailMap y) from
    funext fun i ↦ by simpa only [directionMap,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_right] using congrFun eq (i.natAdd 4))
  have a : x 0=y 0 := congrFun snd 0
  have b : x 1=y 1 := congrFun snd 1
  have d : x 2=y 2 := congrFun snd 2
  have e : x 3=y 3 := by
    have h := congrFun fst 0
    change -μ*x 0+η*x 3= -μ*y 0+η*y 3 at h
    rw [a] at h
    exact mul_left_cancel₀ ne (add_left_cancel h)
  funext i
  fin_cases i <;> assumption

private def features (l u w : k) : Vec k 4 := ![l,u,w,l*(l+1)/u]

/-- In the unreordered twist variables the first output contains the
non-affine coefficient ηλ(λ+1)/u. -/
theorem coefficientFormula (μ η l u w : k) (plus : l+1≠0) (nu : u≠0) :
    segreEndpointCoefficients M c.displacement (c.parameters μ η ![l,u,w])=
      Fin.append (c.J ![-μ*(l+1)+η*(l*(l+1)/u),-μ*u+η*l]) (c.A ![l,u,w]) := by
  let x : Vec k 3 := ![l,u,w]
  have frontEq : front (n:=2) (c.parameters μ η x)=c.A x := by funext i;exact Fin.append_left _ _ i
  have backEq : back (m:=4) (c.parameters μ η x) 1=(-μ*u+η*l)/((l+1)*u) := by simp only [parameters,back,Fin.append_right];rfl 
  rw [segreEndpointCoefficients,frontEq,backEq,c.translate,c.formula,←map_smul]
  congr 2
  ext i
  fin_cases i <;> simp [x] <;> field_simp [plus,nu]

/-- Every three-dimensional component gains four conditions in degree six
in the true coefficient and frequency variables, with arbitrary smaller
endpoint masks. -/
theorem topComponent_fourDirections [Infinite k] (two : (2:k)≠0) (three : (3:k)≠0)
    {μ η : k} (ne : η≠0) (S C : Set (Vec k (4+2)))
    (inside : S⊆twoEndpointFiber M c.displacement (c.J ![μ,η]))
    (onRuling : ∀ z∈S,front (n:=2) z∈LinearMap.range c.A) (top : topComponent S C 3) :
    4≤finrank k (outputDirections (segreEndpointCoefficients M c.displacement) C) := by
  let D := segreEndpointCoefficients M c.displacement
  let W := outputDirections D C
  let L := c.directionMap μ η
  let q := features (k:=k)
  have p₁ : (1:k)+1≠0 := by norm_num at *;assumption
  have p₂ : (2:k)+1≠0 := by norm_num at *;assumption
  have p₃ : (3:k)+1≠0 := by convert mul_ne_zero two two using 1;ring
  have shift (l u w : k) (nl : l≠0) (pl : l+1≠0) (nu : u≠0) :
      L (q l u w-q 1 1 0)∈W := by
    have hit (l u w : k) (nl : l≠0) (pl : l+1≠0) (nu : u≠0) : c.parameters μ η ![l,u,w]∈C :=
      c.parameters_mem_component ne S C inside onRuling top _ nl pl nu
    have mem : D (c.parameters μ η ![l,u,w])-D (c.parameters μ η ![1,1,0])∈W := Submodule.subset_span
      ⟨_,hit l u w nl pl nu,_,hit 1 1 0 one_ne_zero p₁ one_ne_zero,rfl⟩
    apply Eq.mpr (congrArg (fun v ↦ v∈W) ?_) mem
    rw [show D=segreEndpointCoefficients M c.displacement from rfl,c.coefficientFormula μ η l u w pl nu,
      c.coefficientFormula μ η 1 1 0 p₁ one_ne_zero]
    funext i
    cases i using Fin.addCases with
    | left j =>
      simp only [L,directionMap,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_left,Pi.sub_apply]
      rw [←Pi.sub_apply,←map_sub]
      apply congrFun _ j
      apply congrArg c.J
      funext a
      fin_cases a <;> simp [q,features,headMap] <;> ring
    | right j =>
      simp only [L,directionMap,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_right,Pi.sub_apply]
      rw [←Pi.sub_apply,←map_sub]
      apply congrFun _ j
      apply congrArg c.A
      funext a
      fin_cases a <;> rfl
  let a := q 2 1 0-q 1 1 0
  let b := q 1 2 0-q 1 1 0
  let d := q 1 1 1-q 1 1 0
  let e := q 3 1 0-q 1 1 0
  have ma := shift 2 1 0 two p₂ one_ne_zero
  have mb := shift 1 2 0 one_ne_zero p₁ two
  have md := shift 1 1 1 one_ne_zero p₁ one_ne_zero
  have me := shift 3 1 0 three p₃ one_ne_zero
  have image (x : Vec k 4) : L x∈W := by
    have eq : x=x 0 • a+x 1 • b+x 2 • d+((x 3-4*x 0+x 1)/2) • (e-(2:k) • a) := by
      funext i
      fin_cases i <;> simp [a,b,d,e,q,features] <;> field_simp [two] <;> ring
    rw [eq]
    simp only [map_add,map_smul,map_sub]
    exact W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ ma) (W.smul_mem _ mb)) (W.smul_mem _ md))
      (W.smul_mem _ (W.sub_mem me (W.smul_mem _ ma)))
  have inj : Function.Injective (L.codRestrict W image) := fun _ _ h ↦ c.directionMap_injective μ η ne (congrArg Subtype.val h)
  simpa only [finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective inj

end DimensionGrowth.SingleLineOrdinaryRuling.Chart
