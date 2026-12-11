/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.ScrollRecognitionFromMinors
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.ScrollRulingPlanes
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! An extra coordinate on a polynomial family of rulings lengthens the
shortest block with nonzero leading coefficient. The change of frame is
linear in the original ambient coordinates. -/

public noncomputable section
open Module
namespace DimensionGrowth.ScrollBlocks

variable {k : Type} [Field k] {r n : ℕ} (a : Fin r → ℕ)
  (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k))

/-- A coordinate outside a block is assigned zero. This lets the same
linear row operations apply to all block lengths. -/
private def row (T : Vec k (n+1) →ₗ[k] Vec k n) (i : Fin r) (j : ℕ) : Module.Dual k (Vec k (n+1)) :=
  if h : j<a i+1 then ((LinearMap.proj ⟨j,h⟩).comp (LinearMap.proj i)).comp (L.toLinearMap.comp T) else 0

private theorem row_valid (T : Vec k (n+1) →ₗ[k] Vec k n) (x : Vec k (n+1)) (i : Fin r) (j : Fin (a i+1)) :
    row a L T i j.val x=L (T x) i j := by simp [row,j.isLt]

/-- The increased degree of the pivot block. -/
@[expose] def lengthen (h : Fin r) (i : Fin r) := a i + if i=h then 1 else 0

theorem lengthenedFrame (T : Vec k (n+1) →ₗ[k] Vec k n) (p : Vec k (n+1)) (ker : T.ker=k ∙ p)
    (z : Module.Dual k (Vec k (n+1))) (unit : z p≠0) (h : Fin r) (w : Fin r → k)
    (pivot : w h=1) (shortest : ∀ i,w i≠0 → a h≤a i) :
    ∃ E : Vec k (n+1) ≃ₗ[k] ((i : Fin r) → Fin (lengthen a h i+1) → k),
      ∀ x t (u : Vec k r),T x=rulingMap a L (some t) u →
        z x=∑ i,w i*u i*t^(a i+1) →
        ∃ v : Vec k r,∀ i j,E x i j=v i*t^j.val := by
  classical
  let H (j : ℕ) := ∑ i,w i • row a L T i (j+(a i-a h))
  let f (i : Fin r) (j : Fin (lengthen a h i+1)) : Module.Dual k (Vec k (n+1)) :=
    if i=h then (if j.val≤a h then H j.val else z) else row a L T i j.val
  let G := LinearMap.pi (fun i ↦ LinearMap.pi (f i))
  have inj : Function.Injective G := by
    rw [←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x kill
    have vanish (i j) : f i j x=0 := congrFun (congrFun kill i) j
    have away (i : Fin r) (ne : i≠h) (j : ℕ) : row a L T i j x=0 := by
      by_cases valid : j<a i+1
      · have bj : j<lengthen a h i+1 := by simpa [lengthen,ne] using valid
        simpa only [f,ne,ite_false] using vanish i ⟨j,bj⟩
      simp [row,valid]
    have tangent : T x=0 := by
      apply L.injective
      ext i j
      simp only [map_zero,Pi.zero_apply]
      rw [←row_valid a L T x i j]
      by_cases ih : i=h
      · subst i
        have bj : j.val<lengthen a h h+1 := by have := j.isLt;simp [lengthen]
        have eq : H j.val x=0 := by
          simpa only [f,ite_true,ite_eq_left (Nat.le_of_lt_succ j.isLt)] using vanish h ⟨j.val,bj⟩
        simp only [H,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at eq
        rw [Finset.sum_eq_single h (fun i _ ne ↦ by rw [away i ne,mul_zero]) (by simp),
          pivot,Nat.sub_self,add_zero,one_mul] at eq
        exact eq
      exact away i ih j.val
    have btop : a h+1<lengthen a h h+1 := by simp [lengthen]
    have zx : z x=0 := by simpa [f] using vanish h ⟨a h+1,btop⟩
    have member : x∈T.ker := tangent
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (ker ▸ member)
    rw [←hs,map_smul,smul_eq_mul] at zx
    simpa [(mul_eq_zero.mp zx).resolve_right unit] using hs.symm
  have dims : finrank k (Vec k (n+1))=finrank k ((i : Fin r) → Fin (lengthen a h i+1) → k) := by
    have old : n=∑ i,(a i+1) := by simpa only [finrank_fin_fun,finrank_pi_fintype,finrank_self,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using L.finrank_eq
    calc
      _ = n+1 := finrank_fin_fun k
      _ = ∑ i,(lengthen a h i+1) := by
        rw [old]
        simp only [lengthen,show ∀ i : Fin r,a i+(if i=h then 1 else 0)+1=(a i+1)+(if i=h then 1 else 0) from fun i ↦ by omega,
          Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      _ = _ := by rw [finrank_pi_fintype];exact Finset.sum_congr rfl (fun i _ ↦ (finrank_fin_fun k).symm)
  let E := LinearEquiv.ofBijective G ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp inj⟩
  refine ⟨E,?_⟩
  intro x t u image top
  let s := ∑ i,w i*u i*t^(a i-a h)
  refine ⟨fun i ↦ if i=h then s else u i,fun i j ↦ ?_⟩
  change f i j x=_
  by_cases ih : i=h
  · subst i
    simp only [f,ite_true]
    by_cases low : j.val≤a h
    · rw [ite_eq_left low]
      simp only [H,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,s,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases nonzero : w i=0
      · simp [nonzero]
      have ge := shortest i nonzero
      let b : Fin (a i+1) := ⟨j.val+(a i-a h),by omega⟩
      rw [show row a L T i (j.val+(a i-a h)) x=L (T x) i b from row_valid a L T x i b,image,rulingMap_finite]
      simp only [b,pow_add];ring
    · rw [ite_eq_right low,top]
      have lt := j.isLt
      simp only [lengthen,ite_true] at lt
      have last : j.val=a h+1 := by omega
      simp only [s,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases nonzero : w i=0
      · simp [nonzero]
      have ge := shortest i nonzero
      rw [show a i+1=a i-a h+j.val by omega,pow_add];ring
  · simp only [f,ih,ite_false]
    have bj := j.isLt
    simp only [lengthen,ih,ite_false,add_zero] at bj
    let b : Fin (a i+1) := ⟨j.val,bj⟩
    rw [show row a L T i j.val x=L (T x) i b from row_valid a L T x i b,image,rulingMap_finite]

end DimensionGrowth.ScrollBlocks
