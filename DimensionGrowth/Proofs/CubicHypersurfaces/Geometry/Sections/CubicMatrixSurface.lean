/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicMatrixHyperplane
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A rank-two normal to a hyperplane of 2 × 3 matrices identifies the
middle entries of two columns. The remaining column is free. The
resulting adjacent-column frame has block lengths two and one. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem completeTwoColumnTests (α β : Dual k (Vec k 3)) (ind : LinearIndependent k ![α,β]) :
    ∃ γ : Dual k (Vec k 3),∀ u : Vec k 3,α u=0 → β u=0 → γ u=0 → u=0 := by
  let V := Submodule.span k (Set.range ![α,β])
  have r : finrank k V=2 := (finrank_span_eq_card ind).trans (Fintype.card_fin 2)
  have amb : finrank k (Dual k (Vec k 3))=3 := Subspace.dual_finrank_eq.trans (finrank_fin_fun k)
  have proper : V≠⊤ := by intro z; rw [z,finrank_top,amb] at r; omega
  obtain ⟨γ,_,outside⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr proper)
  have all := (ind.finCons outside).span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin,amb])
  refine ⟨γ,fun u hu hv hw ↦ ?_⟩
  let ev := Dual.eval k (Vec k 3) u
  have van : Submodule.span k (Set.range (Fin.cons γ ![α,β]))≤ev.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> first | exact hu | exact hv | exact hw
  rw [all] at van
  exact funext fun i ↦ van (Submodule.mem_top (x:=(LinearMap.proj i : Dual k (Vec k 3))))

/-- Every integral spanning cubic surface in P⁴ whose six matrix
entries have rank five has the (2,1) scroll frame. -/
theorem cubicSurface_of_injectiveColumns [Infinite k] {S : Set (Vec k 5)} (closed : algebraicSet S)
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤)
    (dim : affineDim S=3) (H : Vec k 5 →ₗ[k] Matrix (Fin 2) (Fin 3) k) (inj : Function.Injective H)
    (rank : ∀ x∈S,∀ i j,H x 0 i*H x 1 j=H x 0 j*H x 1 i) : scroll S := by
  obtain ⟨α,β,ind,normal⟩ := cubicSurface_columnHyperplane prime span H inj rank
  obtain ⟨γ,separate⟩ := completeTwoColumnTests α β ind
  let row (i : Fin 2) : Vec k 5 →ₗ[k] Vec k 3 := (LinearMap.proj i).comp H
  let first := LinearMap.pi ![β.comp (row 0),β.comp (row 1),-(α.comp (row 1))]
  let last := LinearMap.pi ![γ.comp (row 0),γ.comp (row 1)]
  let G := first.prod last
  have sep : Function.Injective G := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have x0 : β (H x 0)=0 := congrFun (congrArg Prod.fst hx) 0
    have x1 : β (H x 1)=0 := congrFun (congrArg Prod.fst hx) 1
    have x2 : -α (H x 1)=0 := congrFun (congrArg Prod.fst hx) 2
    have x3 : γ (H x 0)=0 := congrFun (congrArg Prod.snd hx) 0
    have x4 : γ (H x 1)=0 := congrFun (congrArg Prod.snd hx) 1
    have na : α (H x 0)=0 := by simpa only [x1,add_zero] using normal x
    apply inj; rw [map_zero]
    funext i; fin_cases i
    · exact separate _ na x0 x3
    · exact separate _ (neg_eq_zero.mp x2) x1 x4
  have dimension : finrank k (Vec k 5)=finrank k (Vec k 3 × Vec k 2) := by simp [finrank_prod,finrank_fin_fun]
  let E := LinearEquiv.ofBijective G ⟨sep,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimension).mp sep⟩
  let a : Fin 2 → ℕ := ![2,1]
  let L : Vec k 5 ≃ₗ[k] ((i : Fin 2) → Fin (a i+1) → k) :=
    E.trans (LinearEquiv.piFinTwo k (fun i : Fin 2 ↦ Fin (a i+1) → k)).symm
  apply ScrollBlocks.scroll_of_minors a L closed (by exact dim)
  intro x hx i j
  obtain ⟨s,t,u,h0,h1⟩ := cubicColumns_parameters (H x) (rank x hx)
  have middle : t*β u=s*(-α u) := by
    have eq := normal x
    rw [h0,h1,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at eq
    linear_combination eq
  have col (c : ScrollBlocks.Column a) : ∃ z : k,L x c.1 c.2.castSucc=s*z ∧ L x c.1 c.2.succ=t*z := by
    rcases c with ⟨p,q⟩
    fin_cases p
    · change Fin 2 at q
      fin_cases q
      · refine ⟨β u,?_⟩
        change β (H x 0)=_ ∧ β (H x 1)=_
        simp only [h0,h1,map_smul,smul_eq_mul,and_self]
      · refine ⟨-α u,?_⟩
        change β (H x 1)=_ ∧ -α (H x 1)=_
        simp only [h1,map_smul,smul_eq_mul,mul_neg,middle,true_and]
    · change Fin 1 at q
      fin_cases q
      refine ⟨γ u,?_⟩
      change γ (H x 0)=_ ∧ γ (H x 1)=_
      simp only [h0,h1,map_smul,smul_eq_mul,and_self]
  obtain ⟨p,ui,li⟩ := col i
  obtain ⟨q,uj,lj⟩ := col j
  simp only [ScrollBlocks.minor,ScrollBlocks.upper,ScrollBlocks.lower,map_sub,map_mul,ScrollBlocks.eval_entry,ui,li,uj,lj]
  ring

end DimensionGrowth
