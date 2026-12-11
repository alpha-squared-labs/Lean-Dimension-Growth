/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRulingChart
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRulingParameters
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreCentrePencil
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreAxisParameters

/-! Four independent affine directions on each three-dimensional top
component at the codimension-two Segre ruling. -/

@[expose] public noncomputable section
open Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k]

private def rulingSpanVector (s : Bool) (P Y V : Vec k 2) (c : Vec k 4) : Vec k (4+4) :=
  Fin.append (segreRulingTensor s P (c 2 • V+c 3 • Y)) (segreAxisBlocks s (c 0 • P) (c 1 • V+c 2 • Y))

private def rulingSpanLinear (s : Bool) (P Y V : Vec k 2) : Vec k 4 →ₗ[k] Vec k (4+4) where
  toFun := rulingSpanVector s P Y V
  map_add' := by
    intro c d
    funext i
    cases i using Fin.addCases with
    | left j =>
      simp only [rulingSpanVector,Pi.add_apply,Fin.append_left]
      cases s <;> fin_cases j <;> simp [segreRulingTensor,segreFourValues,segreAxisBlocks] <;> ring
    | right j =>
      simp only [rulingSpanVector,Pi.add_apply,Fin.append_right]
      cases s <;> fin_cases j <;> simp [segreAxisBlocks] <;> ring
  map_smul' := by
    intro a c
    funext i
    cases i using Fin.addCases with
    | left j =>
      simp only [rulingSpanVector,Pi.smul_apply,Fin.append_left]
      cases s <;> fin_cases j <;> simp [segreRulingTensor,segreFourValues,segreAxisBlocks] <;> ring
    | right j =>
      simp only [rulingSpanVector,Pi.smul_apply,Fin.append_right]
      cases s <;> fin_cases j <;> simp [segreAxisBlocks] <;> ring

private theorem rulingBasis_injective (V Y : Vec k 2) (ind : segreRulingDet V Y≠0) {a b c d : k}
    (eq : a • V+b • Y=c • V+d • Y) : a=c ∧ b=d := by
  have zero : (a-c) • V+(b-d) • Y=0 := by
    rw [sub_smul,sub_smul,sub_add_sub_comm,eq,sub_self]
  have z := rulingBasis_zero V Y ind zero
  exact ⟨sub_eq_zero.mp z.1,sub_eq_zero.mp z.2⟩

private theorem rulingSpanLinear_injective (s : Bool) (P Y V : Vec k 2) (np : P≠0) (ind : segreRulingDet V Y≠0) :
    Function.Injective (rulingSpanLinear s P Y V) := by
  obtain ⟨i,ni⟩ := Function.ne_iff.mp np
  change P i≠0 at ni
  intro c d eq
  have head (j : Fin 2) : P i*(c 2 • V+c 3 • Y) j=P i*(d 2 • V+d 3 • Y) j := by
    simpa only [rulingSpanLinear,rulingSpanVector,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_left,rulingEntry_value]
      using congrFun eq ((rulingEntry s i j).castAdd 4)
  have a := rulingBasis_injective V Y ind (funext fun j ↦ mul_left_cancel₀ ni (head j))
  have tail (j : Fin 4) : segreAxisBlocks s (c 0 • P) (c 1 • V+c 2 • Y) j=segreAxisBlocks s (d 0 • P) (d 1 • V+d 2 • Y) j := by
    simpa only [rulingSpanLinear,rulingSpanVector,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_right] using congrFun eq (j.natAdd 4)
  have t₀ : c 0 • P=d 0 • P := by
    funext j
    cases s <;> fin_cases j <;> first | exact tail 0 | exact tail 1 | exact tail 2 | exact tail 3
  have t₁ : c 1 • V+c 2 • Y=d 1 • V+d 2 • Y := by
    funext j
    cases s <;> fin_cases j <;> first | exact tail 0 | exact tail 1 | exact tail 2 | exact tail 3
  have fst := smul_left_injective k np t₀
  have snd := rulingBasis_injective V Y ind t₁
  funext j
  fin_cases j <;> first | exact fst | exact snd.1 | exact a.1 | exact a.2

/-- Every three-dimensional top component of the independent shared
factor fibre spans four affine directions of the original coefficient
map. The choices λ,d∈{1,2}, t∈{0,-1,1} already detect all four. -/
theorem trilinear_threeDimensional_rulingSpan [Infinite k] (M : NormalForms k 4 4)
    (tensor : ∀ x,M.mapValue x=segreFourValues x) (two : (2:k)≠0) (three : (3:k)≠0)
    (s : Bool) (P Y V : Vec k 2) (np : P≠0) (ind : segreRulingDet V Y≠0) (C : Set (Vec k (4+2)))
    (top : topComponent (twoEndpointFiber M (segreAxisBlocks s P Y) (segreRulingTensor s P V)) C 3) :
    4≤finrank k (outputDirections (segreEndpointCoefficients M (segreAxisBlocks s P Y)) C) := by
  let D := segreEndpointCoefficients M (segreAxisBlocks s P Y)
  let W := outputDirections D C
  let L := rulingSpanLinear s P Y V
  let Z := segreRulingParam s P Y V
  let q (l d t : k) := (![l,d,t,t*(t+1)/d] : Vec k 4)
  have incl := segreRuling_parameters_mem_component M tensor s P Y V np ind C top
  have value (l d t : k) (plus : l+1≠0) (nd : d≠0) : D (Z l d t)=L (q l d t) :=
    segreRuling_coefficientFormula M tensor s P Y V l d t plus nd
  have p₁ : (1:k)+1≠0 := by norm_num at *; assumption
  have p₂ : (2:k)+1≠0 := by norm_num at *; assumption
  let orig := q 1 1 0
  have hit (l d t : k) (nl : l≠0) (plus : l+1≠0) (nd : d≠0) : L (q l d t-orig)∈W := by
    have h : D (Z l d t)-D (Z 1 1 0)∈W := Submodule.subset_span
      ⟨Z l d t,incl l d t nl plus nd,Z 1 1 0,incl 1 1 0 one_ne_zero p₁ one_ne_zero,rfl⟩
    simpa only [value l d t plus nd,value 1 1 0 p₁ one_ne_zero,orig,map_sub] using h
  have image (c : Vec k 4) : L c∈W := by
    have eq : c=c 0 • (q 2 1 0-orig)+c 1 • (q 1 2 0-orig)+
        (c 3/2-c 2) • (q 1 1 (-1)-orig)+(c 3/2) • (q 1 1 1-orig) := by
      funext i
      fin_cases i <;> simp [q,orig] <;> field_simp [two] <;> ring
    rw [eq,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
    exact W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ (hit 2 1 0 two p₂ one_ne_zero))
      (W.smul_mem _ (hit 1 2 0 one_ne_zero p₁ two))) (W.smul_mem _ (hit 1 1 (-1) one_ne_zero p₁ one_ne_zero)))
      (W.smul_mem _ (hit 1 1 1 one_ne_zero p₁ one_ne_zero))
  have inj : Function.Injective (L.codRestrict W image) := fun _ _ h ↦ rulingSpanLinear_injective s P Y V np ind (congrArg Subtype.val h)
  simpa only [finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective inj

/-- For arbitrary original parameters in the codimension-two critical
stratum the actual top-component affine span supplies four more
frequency conditions, in either ruling. -/
theorem trilinear_threeDimensional_independentSpan [IsAlgClosed k] (M : NormalForms k 4 4)
    (tensor : ∀ x,M.mapValue x=segreFourValues x) (two : (2:k)≠0) (three : (3:k)≠0) (p v : Vec k 4)
    (nz : M.mapValue p≠0) (indep : ¬∃ a : k,v=a • M.mapValue p) (dim : 3≤affineDim (twoEndpointFiber M p v))
    (C : Set (Vec k (4+2))) (top : topComponent (twoEndpointFiber M p v) C 3) :
    4≤finrank k (outputDirections (segreEndpointCoefficients M p) C) := by
  have run (s : Bool) (P Y V : Vec k 2) (pEq : p=segreAxisBlocks s P Y) (vEq : v=segreRulingTensor s P V) :
      4≤finrank k (outputDirections (segreEndpointCoefficients M p) C) := by
    have non : P≠0 ∧ Y≠0 := by
      have avoid := nz
      rw [pEq,tensor] at avoid
      exact ⟨fun h ↦ avoid ((segreAxis_output_zero s P Y).mpr (Or.inl h)),
        fun h ↦ avoid ((segreAxis_output_zero s P Y).mpr (Or.inr h))⟩
    have ind : segreRulingDet V Y≠0 := by
      intro h
      have opposite : Y 0*V 1-Y 1*V 0=0 := by dsimp [segreRulingDet] at h; linear_combination -h
      obtain ⟨a,ha⟩ := binary_multiple non.2 opposite
      apply indep
      refine ⟨a,?_⟩
      rw [vEq,pEq,tensor,ha]
      cases s <;> funext i <;> fin_cases i <;> simp [segreRulingTensor,segreFourValues,segreAxisBlocks] <;> ring
    rw [pEq,vEq] at top
    rw [pEq]
    exact trilinear_threeDimensional_rulingSpan M tensor two three s P Y V non.1 ind C top
  rcases trilinear_threeDimensional_ruling M tensor p v nz dim with ⟨V,h⟩|⟨X,h⟩
  · exact run false (front (n:=2) p) (back (m:=2) p) V (funext fun i ↦ by fin_cases i <;> rfl) h
  · exact run true (back (m:=2) p) (front (n:=2) p) X (funext fun i ↦ by fin_cases i <;> rfl) h

end DimensionGrowth
