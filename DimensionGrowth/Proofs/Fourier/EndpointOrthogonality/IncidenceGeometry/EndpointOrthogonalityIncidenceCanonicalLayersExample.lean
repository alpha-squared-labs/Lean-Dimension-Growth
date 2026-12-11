/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalSupportCut
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import Mathlib.Algebra.MvPolynomial.Funext

/-! For the split cubic `a x²`, closed incidence can refine the canonical support layers at a
point of a constructible endpoint. The example uses an endpoint with a nonclosed complement. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.EndpointOrthogonality.CanonicalLayersExample
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K]
def mask (x y : K) : Prop := y≠0 ∨ x=0
def parameter : Set (Vec K 4) := {z | z 2≠0 ∧ z 3=0 ∧ mask (z 0) (z 1)}
def reduced : Set (Vec K 4) := {z | z ∈ parameter ∧ z 2*(z 0)^2=0}

theorem reduced_iff (z : Vec K 4) : z ∈ reduced ↔ z 2≠0 ∧ z 3=0 ∧ z 0=0 := by
  constructor
  · rintro ⟨⟨b,r,_⟩,a⟩
    exact ⟨b,r,pow_eq_zero_iff (by decide : 2≠0) |>.mp ((mul_eq_zero.mp a).resolve_left b)⟩
  · rintro ⟨b,r,x⟩
    exact ⟨⟨b,r,Or.inr x⟩,by rw [x];simp⟩

/-- Replacing the endpoint mask by the whole normal plane has exactly the
same single-scalar incidence at the indicated frequency. -/
theorem univReplacement (z : Vec K 4) :
    z ∈ reduced ↔ z 2≠0 ∧ z 3=0 ∧ z 2*(z 0)^2=0 := by
  rw [reduced_iff]
  constructor
  · rintro ⟨b,r,x⟩
    exact ⟨b,r,by simp [x]⟩
  · rintro ⟨b,r,a⟩
    exact ⟨b,r,(pow_eq_zero_iff (by decide : 2≠0)).mp ((mul_eq_zero.mp a).resolve_left b)⟩

variable [Infinite K]
local notation "cl" S:arg => zeroLocus K (vanishingIdeal K S)

private theorem lineClosure {n : ℕ} (S : Set (Vec K n)) (P : Vec (Poly K 1) n)
    (h : ∀ w : K, w≠0 → (fun i ↦ aeval (fun _ : Fin 1 ↦ w) (P i)) ∈ S) :
    (fun i ↦ aeval (fun _ : Fin 1 ↦ (0:K)) (P i)) ∈ cl S := by
  intro p hp
  let q := aeval P p
  have mulZero : (X (0:Fin 1))*q=0 := MvPolynomial.funext fun w ↦ by
    simp only [map_zero,map_mul,eval_X]
    by_cases zero : w 0=0
    · rw [zero,zero_mul]
    · apply mul_eq_zero_of_right
      change aeval w (aeval P p)=0
      rw [comp_aeval_apply]
      apply hp
      have eq : w=(fun _ ↦ w 0) := funext (fun i ↦ congrArg w (Subsingleton.elim i 0))
      rw [eq]
      exact h (w 0) zero
  have qz : q=0 := (mul_eq_zero.mp mulZero).resolve_left (X_ne_zero _)
  rw [←comp_aeval_apply]
  exact (congrArg (aeval (fun _ : Fin 1 ↦ (0:K))) qz).trans (map_zero _)

private theorem horizontal (x : K) : ![x,0,1,0] ∈ cl (parameter (K:=K)) := by
  let P : Vec (Poly K 1) 4 := ![C x,X 0,1,0]
  have formula (w : K) : (fun i ↦ aeval (fun _ : Fin 1 ↦ w) (P i)) = ![x,w,1,0] := by
    funext i
    fin_cases i <;> simp [P]
  rw [←formula 0]
  apply lineClosure
  intro w nz
  rw [formula]
  exact ⟨one_ne_zero,rfl,Or.inl nz⟩

/-- At b=1,r=0,x=y=0 the original mask reaches its second canonical
layer, while the reduced incidence retains the point in its first layer. -/
theorem differentSupportLayers :
    (![0,0,1,0] : Vec K 4) ∈ Deligne.supportRemainder (parameter (K:=K)) ∧
    (![0,0,1,0] : Vec K 4) ∉ Deligne.supportRemainder (reduced (K:=K)) := by
  constructor
  · refine ⟨⟨one_ne_zero,rfl,Or.inr rfl⟩,?_⟩
    let P : Vec (Poly K 1) 4 := ![X 0,0,1,0]
    have formula (w : K) : (fun i ↦ aeval (fun _ : Fin 1 ↦ w) (P i)) = ![w,0,1,0] := by
      funext i
      fin_cases i <;> simp [P]
    rw [←formula 0]
    apply lineClosure
    intro w nz
    rw [formula]
    refine ⟨horizontal w,?_⟩
    rintro ⟨_,_,h|h⟩
    · exact h rfl
    · exact nz h
  · rintro ⟨_,bad⟩
    have kill : X (2:Fin 4) ∈ vanishingIdeal K ((cl (reduced (K:=K))) \ reduced) := by
      rintro z ⟨hc,miss⟩
      have coordinate (i : Fin 4) (h : ∀ z : Vec K 4, z ∈ reduced → z i=0) : z i=0 := by
        simpa only [aeval_X] using hc (X i) (fun z hz ↦ (aeval_X z i).trans (h z hz))
      have x := coordinate 0 (fun z hz ↦ ((reduced_iff z).mp hz).2.2)
      have r := coordinate 3 (fun z hz ↦ ((reduced_iff z).mp hz).2.1)
      rw [aeval_X]
      by_contra nz
      exact miss ((reduced_iff z).mpr ⟨nz,r,x⟩)
    have ht := bad (X 2) kill
    rw [aeval_X] at ht
    exact one_ne_zero ht

end DimensionGrowth.EndpointOrthogonality.CanonicalLayersExample
