/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreAxisParameters
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierTopSupport

/-! The actual coefficient map on the two axis cases of `Claim.ternaryQuadricsOrRankOneSection`. Its
differences span five independent directions on every four-dimensional
geometric component, as required for the degree-eight support. -/

@[expose] public noncomputable section
open Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k]

def segreEndpointCoefficients (M : NormalForms k 4 4) (p : Vec k 4) (z : Vec k (4+2)) : Vec k (4+4) :=
  Fin.append (back (m:=4) z 1 • M.mapValue (front (n:=2) z+p)) (front (n:=2) z)

/-- Writing U=sρ(1-ρ), the two blocks of the actual coefficient map
are U times X tensor Y and the pair (X,-ρY), with either binary order. -/
theorem segreAxis_coefficientFormula (M : NormalForms k 4 4) (tensor : ∀ x,M.mapValue x=segreFourValues x)
    (swap : Bool) (Y X : Vec k 2) (s ρ : k) :
    segreEndpointCoefficients M (segreAxisBlocks swap 0 Y) (segreAxisParam swap Y X s ρ)=
      Fin.append ((s*ρ*(1-ρ)) • segreFourValues (segreAxisBlocks swap X Y)) (segreAxisBlocks swap X ((-ρ) • Y)) := by
  have h : front (n:=2) (segreAxisParam swap Y X s ρ)=segreAxisBlocks swap X ((-ρ) • Y) :=
    funext (Fin.append_left (segreAxisBlocks swap X ((-ρ) • Y)) ![s*(1-ρ),s*ρ])
  have t : back (m:=4) (segreAxisParam swap Y X s ρ) 1=s*ρ :=
    Fin.append_right (segreAxisBlocks swap X ((-ρ) • Y)) ![s*(1-ρ),s*ρ] 1
  rw [segreEndpointCoefficients,h,t,tensor]
  apply congrArg (fun q : Vec k 4 ↦ Fin.append q (segreAxisBlocks swap X ((-ρ) • Y)))
  cases swap <;> funext i <;> fin_cases i <;> simp [segreFourValues,segreAxisBlocks] <;> ring

private def axisSpanVector (swap : Bool) (Y : Vec k 2) (c : Vec k 5) : Vec k (4+4) :=
  Fin.append (segreFourValues (segreAxisBlocks swap ![c 0,c 1] Y))
    (segreAxisBlocks swap ![c 2,c 3] (c 4 • Y))

private def axisSpanLinear (swap : Bool) (Y : Vec k 2) : Vec k 5 →ₗ[k] Vec k (4+4) where
  toFun := axisSpanVector swap Y
  map_add' := by
    intro c d
    funext i
    cases i using Fin.addCases with
    | left j =>
      simp only [axisSpanVector,Pi.add_apply,Fin.append_left]
      cases swap <;> fin_cases j <;> simp [segreFourValues,segreAxisBlocks,add_mul,mul_add]
    | right j =>
      simp only [axisSpanVector,Pi.add_apply,Fin.append_right]
      cases swap <;> fin_cases j <;> simp [segreAxisBlocks,add_mul]
  map_smul' := by
    intro a c
    funext i
    cases i using Fin.addCases with
    | left j =>
      simp only [axisSpanVector,Pi.smul_apply,Fin.append_left]
      cases swap <;> fin_cases j <;> simp [segreFourValues,segreAxisBlocks,mul_left_comm,mul_assoc]
    | right j =>
      simp only [axisSpanVector,Pi.smul_apply,Fin.append_right]
      cases swap <;> fin_cases j <;> simp [segreAxisBlocks,mul_assoc]

private theorem axisSpanLinear_injective (swap : Bool) (Y : Vec k 2) (ny : Y≠0) :
    Function.Injective (axisSpanLinear swap Y) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ny
  change Y j≠0 at hj
  intro c d eq
  have head (i : Fin 4) : segreFourValues (segreAxisBlocks swap ![c 0,c 1] Y) i=
      segreFourValues (segreAxisBlocks swap ![d 0,d 1] Y) i := by
    simpa only [axisSpanLinear,axisSpanVector,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_left] using congrFun eq (i.castAdd 4)
  have tail (i : Fin 4) : segreAxisBlocks swap ![c 2,c 3] (c 4 • Y) i=segreAxisBlocks swap ![d 2,d 3] (d 4 • Y) i := by
    simpa only [axisSpanLinear,axisSpanVector,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_right] using congrFun eq (i.natAdd 4)
  funext i
  fin_cases i <;> fin_cases j <;> cases swap <;> first
    | exact mul_right_cancel₀ hj (head 0) | exact mul_right_cancel₀ hj (head 1)
    | exact mul_right_cancel₀ hj (head 2) | exact mul_right_cancel₀ hj (head 3)
    | exact mul_left_cancel₀ hj (head 0) | exact mul_left_cancel₀ hj (head 1)
    | exact mul_left_cancel₀ hj (head 2) | exact mul_left_cancel₀ hj (head 3)
    | exact tail 0 | exact tail 1 | exact tail 2 | exact tail 3
    | exact mul_right_cancel₀ hj (tail 0) | exact mul_right_cancel₀ hj (tail 1)
    | exact mul_right_cancel₀ hj (tail 2) | exact mul_right_cancel₀ hj (tail 3)

private def axisSpanCoordinates (X : Vec k 2) (s ρ : k) : Vec k 5 :=
  ![s*ρ*(1-ρ)*X 0,s*ρ*(1-ρ)*X 1,X 0,X 1,-ρ]

private theorem axisSpanCoordinates_value (M : NormalForms k 4 4) (tensor : ∀ x,M.mapValue x=segreFourValues x)
    (swap : Bool) (Y X : Vec k 2) (s ρ : k) :
    segreEndpointCoefficients M (segreAxisBlocks swap 0 Y) (segreAxisParam swap Y X s ρ)=
      axisSpanLinear swap Y (axisSpanCoordinates X s ρ) := by
  rw [segreAxis_coefficientFormula M tensor]
  change _=axisSpanVector swap Y (axisSpanCoordinates X s ρ)
  funext i
  cases i using Fin.addCases with
  | left j =>
    simp only [axisSpanVector,Fin.append_left]
    cases swap <;> fin_cases j <;> simp [axisSpanCoordinates,segreFourValues,segreAxisBlocks] <;> ring
  | right j =>
    simp only [axisSpanVector,Fin.append_right]
    cases swap <;> fin_cases j <;> simp [axisSpanCoordinates,segreAxisBlocks]

/-- Every four-dimensional component of the two-endpoint fibre at
(p,v)=((0,Y),0) or ((Y,0),0) has coefficient-image affine span at
least five. This is in the original eight frequency coordinates. -/
theorem trilinear_fourDimensional_axisSpan [Infinite k] (M : NormalForms k 4 4)
    (tensor : ∀ x,M.mapValue x=segreFourValues x) (two : (2:k)≠0) (swap : Bool) (Y : Vec k 2) (ny : Y≠0)
    (C : Set (Vec k (4+2))) (top : topComponent (twoEndpointFiber M (segreAxisBlocks swap 0 Y) 0) C 4) :
    5≤finrank k (outputDirections (segreEndpointCoefficients M (segreAxisBlocks swap 0 Y)) C) := by
  let D := segreEndpointCoefficients M (segreAxisBlocks swap 0 Y)
  let W := outputDirections D C
  let L := axisSpanLinear swap Y
  let Z := segreAxisParam swap Y
  let a := (axisSpanCoordinates : Vec k 2 → k → k → Vec k 5)
  have incl := segreAxis_parameters_mem_component M tensor swap Y C top
  have value (x : Vec k 2) (s ρ : k) : D (Z x s ρ)=L (a x s ρ) := axisSpanCoordinates_value M tensor swap Y x s ρ
  have origin : a 0 0 0=0 := by funext i; fin_cases i <;> simp [a,axisSpanCoordinates]
  have hit (x : Vec k 2) (s ρ : k) : L (a x s ρ)∈W := by
    have h : D (Z x s ρ)-D (Z 0 0 0)∈W := Submodule.subset_span ⟨Z x s ρ,incl x s ρ,Z 0 0 0,incl 0 0 0,rfl⟩
    simpa only [value,origin,map_zero,sub_zero] using h
  have image (c : Vec k 5) : L c∈W := by
    let u : Vec k 2 := ![c 0,c 1]
    let x : Vec k 2 := ![c 2,c 3]
    have eq : c= (-(2:k))⁻¹ • (a u 1 (-1)-a u 0 (-1))+a x 0 0+a 0 0 (-c 4) := by
      funext i
      fin_cases i <;> simp [a,axisSpanCoordinates,x,u] <;> field_simp [two] <;> ring
    rw [eq,map_add,map_add,map_smul,map_sub]
    exact W.add_mem (W.add_mem (W.smul_mem _ (W.sub_mem (hit u 1 (-1)) (hit u 0 (-1)))) (hit x 0 0)) (hit 0 0 (-c 4))
  have inj : Function.Injective (L.codRestrict W image) := fun _ _ h ↦ axisSpanLinear_injective swap Y ny (congrArg Subtype.val h)
  simpa only [finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective inj

/-- For arbitrary original parameters with a four-dimensional fibre,
every top component gives the five directions needed in addition to
the six base conditions. -/
theorem trilinear_fourDimensional_topSpan [IsAlgClosed k] (M : NormalForms k 4 4)
    (tensor : ∀ x,M.mapValue x=segreFourValues x) (two : (2:k)≠0) (p v : Vec k 4)
    (dim : 4≤affineDim (twoEndpointFiber M p v)) (C : Set (Vec k (4+2))) (top : topComponent (twoEndpointFiber M p v) C 4) :
    5≤finrank k (outputDirections (segreEndpointCoefficients M p) C) := by
  obtain ⟨zero,nonempty⟩ := trilinear_fourDimensional_centre M tensor p v dim
  have hv := zeroCentre_zeroDisplacement_output M p v zero nonempty
  subst v
  have np : p≠0 := by
    rintro rfl
    rw [zeroCentre_origin_empty] at nonempty
    exact Set.not_nonempty_empty nonempty
  obtain ⟨s,Y,e⟩ : ∃ (s : Bool) (Y : Vec k 2),p=segreAxisBlocks s 0 Y := by
    rcases (segreFour_zero_iff p).mp ((tensor p).symm.trans zero) with ⟨a,b⟩|⟨a,b⟩
    · refine ⟨false,![p 2,p 3],funext fun i ↦ ?_⟩
      fin_cases i <;> simp [segreAxisBlocks,a,b]
    · refine ⟨true,![p 0,p 1],funext fun i ↦ ?_⟩
      fin_cases i <;> simp [segreAxisBlocks,a,b]
  have ny : Y≠0 := by
    intro zero
    apply np
    rw [e,zero]
    cases s <;> funext i <;> fin_cases i <;> rfl
  rw [e] at top ⊢
  exact trilinear_fourDimensional_axisSpan M tensor two s Y ny C top

end DimensionGrowth
