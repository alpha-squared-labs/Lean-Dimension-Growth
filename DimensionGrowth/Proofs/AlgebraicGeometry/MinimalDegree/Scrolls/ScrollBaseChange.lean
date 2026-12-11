/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.ScrollRulingPlanes
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A change of homogeneous coordinates on the base of a scroll moves
any chosen ruling to infinity. Each block uses successive differences
of consecutive entries, including the unchanged blocks of degree zero. -/

@[expose] public noncomputable section
open Module
namespace DimensionGrowth.ScrollBlocks
variable {k : Type} [Field k]

private def difference (b : k) (d : ℕ) : Vec k (d+2) →ₗ[k] Vec k (d+1) :=
  LinearMap.pi fun j ↦ LinearMap.proj j.succ-b • LinearMap.proj j.castSucc

private def shear (b : k) : (d : ℕ) → Module.End k (Vec k (d+1))
  | 0 => LinearMap.id
  | d+1 => LinearMap.pi (Fin.cases (LinearMap.proj 0) fun j ↦
      (LinearMap.proj j).comp ((shear b d).comp (difference b d)))

private theorem shear_injective (b : k) (d : ℕ) : Function.Injective (shear b d) := by
  induction d with
  | zero => exact Function.injective_id
  | succ d ih =>
    rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have head : x 0=0 := congrFun hx 0
    have diff : difference b d x=0 := ih (show shear b d (difference b d x)=shear b d 0 from by
      rw [map_zero]
      exact funext fun j ↦ congrFun hx j.succ)
    funext j
    induction j using Fin.induction with
    | zero => exact head
    | succ j hj =>
      have h : x j.succ-b*x j.castSucc=0 := congrFun diff j
      change x j.castSucc=0 at hj
      simpa [hj] using h

private def shearEquiv (b : k) (d : ℕ) : Vec k (d+1) ≃ₗ[k] Vec k (d+1) :=
  LinearEquiv.ofBijective (shear b d) ⟨shear_injective b d,LinearMap.injective_iff_surjective.mp (shear_injective b d)⟩

private def block (d : ℕ) (u s t : k) (j : Fin (d+1)) : k := u*s^(d-j.val)*t^j.val

private theorem shear_block (b : k) (d : ℕ) (u s t : k) :
    shear b d (block d u s t)=block d u s (t-b*s) := by
  induction d generalizing u with
  | zero =>
    ext j
    fin_cases j
    simp [shear,block]
  | succ d ih =>
    have diff : difference b d (block (d+1) u s t)=block d (u*(t-b*s)) s t := by
      funext j
      change u*s^(d+1-j.succ.val)*t^j.succ.val-b*(u*s^(d+1-j.val)*t^j.val)=_
      have exp : d+1-j.val=(d-j.val)+1 := by have := j.isLt;omega
      simp only [Fin.val_succ,Nat.add_sub_add_right,exp,pow_succ,block]
      ring
    funext j
    cases j using Fin.cases with
    | zero => simp [shear,block]
    | succ j =>
      change (shear b d (difference b d (block (d+1) u s t))) j=_
      rw [diff,ih]
      simp only [block,Fin.val_succ,Nat.add_sub_add_right,pow_succ]
      ring

variable {n r : ℕ} (a : Fin r → ℕ) (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k))

/-- The new homogeneous base coordinates are (t−bs,s), so [1:b]
has coordinates [0:1] in this frame. -/
@[no_expose] def baseChangeFrame (b : k) : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k) :=
  L.trans (LinearEquiv.piCongrRight fun i ↦ (shearEquiv b (a i)).trans (LinearEquiv.funCongrLeft k k Fin.revPerm))

theorem baseChangeFrame_values (b : k) (x : Vec k n) (u : Vec k r) (s t : k)
    (values : ∀ i j,L x i j=u i*s^(a i-j.val)*t^j.val) (i : Fin r) (j : Fin (a i+1)) :
    baseChangeFrame a L b x i j=u i*(t-b*s)^(a i-j.val)*s^j.val := by
  change shear b (a i) (L x i) j.rev=_
  rw [show L x i=block (a i) (u i) s t from funext (values i),shear_block]
  have e : j.rev.val=a i-j.val := by rw [Fin.val_rev];omega
  have other : a i-j.rev.val=j.val := by have := j.isLt;omega
  unfold block
  rw [other,e]
  ring

theorem baseChangeFrame_parameters (b : k) : scrollParameters a (baseChangeFrame a L b)=scrollParameters a L := by
  ext x
  constructor
  · rintro ⟨s,t,u,hx⟩
    let w (i : Fin r) := block (a i) (u i) t (s+b*t)
    let y := L.symm w
    have hy (i j) : L y i j=u i*t^(a i-j.val)*(s+b*t)^j.val := by simp [y,w,block]
    have eq : y=x := (baseChangeFrame a L b).injective (by
      ext i j
      rw [baseChangeFrame_values a L b y u t (s+b*t) hy i j,add_sub_cancel_right,hx])
    exact ⟨t,s+b*t,u,eq ▸ hy⟩
  · rintro ⟨s,t,u,hx⟩
    exact ⟨t-b*s,s,u,baseChangeFrame_values a L b x u s t hx⟩

theorem baseChangeFrame_ruling (b : k) :
    rulingPlane a (baseChangeFrame a L b) none=rulingPlane a L (some b) := by
  rw [←rulingMap_range,←rulingMap_range]
  congr 1
  apply LinearMap.ext
  intro u
  apply (baseChangeFrame a L b).injective
  ext i j
  have values (i j) : L (rulingMap a L (some b) u) i j=u i*(1:k)^(a i-j.val)*b^j.val := by
    simpa using rulingMap_finite a L b u i j
  rw [rulingMap_infinity,baseChangeFrame_values a L b _ u 1 b values]
  by_cases last : j.val=a i
  · simp [last]
  · have smaller : j.val<a i := by have := j.isLt;omega
    simp [last,zero_pow (Nat.sub_ne_zero_of_lt smaller)]

/-- A ruling at any base parameter can be taken as the infinite ruling,
keeping the original parametrized set and every block length. -/
theorem exists_infinityFrame (p : Option k) :
    ∃ L' : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k),
      scrollParameters a L'=scrollParameters a L ∧ rulingPlane a L' none=rulingPlane a L p := by
  cases p with
  | none => exact ⟨L,rfl,rfl⟩
  | some b => exact ⟨_,baseChangeFrame_parameters a L b,baseChangeFrame_ruling a L b⟩

end DimensionGrowth.ScrollBlocks
