/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalCubicColumnFrame
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The unique relation among five independent coordinates in a
two-by-three matrix cannot be a decomposable tensor. Otherwise the
rank-one locus in this hyperplane is a union of two proper linear
spaces. The proof tests the original prime ideal and keeps all changes
of coordinates linear. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

private theorem noSpanningLinearProduct {S : Set (Vec k n)} (prime : (vanishingIdeal k S).IsPrime)
    (span : Submodule.span k S=⊤) (g h : Dual k (Vec k n)) (ng : g≠0) (nh : h≠0)
    (van : ∀ x∈S,g x*h x=0) : False := by
  have proper (p : Dual k (Vec k n)) (np : p≠0) : functionalPolynomial p∉vanishingIdeal k S := by
    intro mem
    have le := Submodule.span_le.mpr (show S⊆(p.ker : Set _) from fun x hx ↦ (eval_functionalPolynomial p x).symm.trans (mem _ hx))
    apply np
    exact LinearMap.ext fun x ↦ le (span ▸ Submodule.mem_top (x:=x))
  have prod : functionalPolynomial g*functionalPolynomial h∈vanishingIdeal k S := by
    intro x hx
    change eval x (functionalPolynomial g*functionalPolynomial h)=0
    rw [map_mul,eval_functionalPolynomial,eval_functionalPolynomial]; exact van x hx
  exact (prime.mem_or_mem prod).elim (proper g ng) (proper h nh)

private theorem noRankOneMatrixNormal {S : Set (Vec k n)} (prime : (vanishingIdeal k S).IsPrime)
    (span : Submodule.span k S=⊤) (H : Vec k n →ₗ[k] Matrix (Fin 2) (Fin 3) k)
    (rank : ∀ x∈S,∀ i j,H x 0 i*H x 1 j=H x 0 j*H x 1 i)
    (a b : k) (nr : a≠0 ∨ b≠0) (γ : Dual k (Vec k 3)) (ng : γ≠0)
    (image : ∀ A : Matrix (Fin 2) (Fin 3) k,A∈H.range ↔ a*γ (A 0)+b*γ (A 1)=0) : False := by
  classical
  obtain ⟨y,hy⟩ := (LinearMap.range_eq_top.mp (Dual.range_eq_top_of_ne_zero ng)) 1
  have dims := Dual.finrank_ker_add_one_of_ne_zero ng
  rw [finrank_fin_fun] at dims
  have nontriv : γ.ker≠⊥ := by intro b; rw [b,finrank_bot] at dims; omega
  obtain ⟨z,kz,nz⟩ := (Submodule.ne_bot_iff _).mp nontriv
  obtain ⟨j,nj⟩ := Function.ne_iff.mp nz
  change z j≠0 at nj
  obtain ⟨i,active⟩ : ∃ i : Fin 2,(![-b,a] : Vec k 2) i≠0 := by
    rcases nr with h|h
    · exact ⟨1,h⟩
    · exact ⟨0,neg_ne_zero.mpr h⟩
  let row (i : Fin 2) : Vec k n →ₗ[k] Vec k 3 := (LinearMap.proj i).comp H
  let g := γ.comp (row i)
  let h := a • ((LinearMap.proj j).comp (row 0)) + b • ((LinearMap.proj j).comp (row 1))
  apply noSpanningLinearProduct prime span g h
  · let B : Matrix (Fin 2) (Fin 3) k := ![(-b) • y,a • y]
    have inside : B∈H.range := (image B).mpr (by simp [B,hy]; ring)
    obtain ⟨x,hx⟩ := inside
    intro zero
    have test : γ (H x i)=0 := DFunLike.congr_fun zero x
    rw [hx] at test
    have val : γ (B i)=(![-b,a] : Vec k 2) i := by fin_cases i <;> simp [B,hy]
    exact active (val.symm.trans test)
  · obtain ⟨s,t,hit⟩ : ∃ s t : k, a*s+b*t≠0 := by
      rcases nr with h|h
      · exact ⟨1,0,by simpa using h⟩
      · exact ⟨0,1,by simpa using h⟩
    let B : Matrix (Fin 2) (Fin 3) k := ![s • z,t • z]
    have inside : B∈H.range := (image B).mpr (by simp [B,show γ z=0 from kz])
    obtain ⟨x,hx⟩ := inside
    intro zero
    have test : a*H x 0 j+b*H x 1 j=0 := DFunLike.congr_fun zero x
    rw [hx] at test
    change a*(s*z j)+b*(t*z j)=0 at test
    apply mul_ne_zero hit nj; linear_combination test
  · intro x hx
    obtain ⟨s,t,u,h0,h1⟩ := cubicColumns_parameters (H x) (rank x hx)
    have vanished := (image (H x)).mp (LinearMap.mem_range_self H x)
    rw [h0,h1,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at vanished
    change γ (H x i)*(a*H x 0 j+b*H x 1 j)=0
    fin_cases i
    · change γ (H x 0)*(a*H x 0 j+b*H x 1 j)=0
      simp only [h0,h1,map_smul,Pi.smul_apply,smul_eq_mul]
      linear_combination (s*u j)*vanished
    · change γ (H x 1)*(a*H x 0 j+b*H x 1 j)=0
      simp only [h0,h1,map_smul,Pi.smul_apply,smul_eq_mul]
      linear_combination (t*u j)*vanished

/-- The hyperplane spanned by the five matrix coordinates has an
equation α(row₀)+β(row₁)=0 with independent coefficient rows. -/
theorem cubicSurface_columnHyperplane {S : Set (Vec k 5)} (prime : (vanishingIdeal k S).IsPrime)
    (span : Submodule.span k S=⊤) (H : Vec k 5 →ₗ[k] Matrix (Fin 2) (Fin 3) k) (inj : Function.Injective H)
    (rank : ∀ x∈S,∀ i j,H x 0 i*H x 1 j=H x 0 j*H x 1 i) :
    ∃ α β : Dual k (Vec k 3), LinearIndependent k ![α,β] ∧
      ∀ x,α (H x 0)+β (H x 1)=0 := by
  have r := (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun k)
  have amb : finrank k (Matrix (Fin 2) (Fin 3) k)=6 := by change finrank k (Fin 2 → Vec k 3)=6; simp [finrank_pi_fintype]
  have proper : H.range≠⊤ := by intro z; rw [z,finrank_top,amb] at r; omega
  obtain ⟨f,nf,inside⟩ := H.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr proper)
  have height := Dual.finrank_ker_add_one_of_ne_zero nf
  rw [amb] at height
  have eq : H.range=f.ker := Submodule.eq_of_le_of_finrank_le inside (by omega)
  let α := f.comp (LinearMap.single (φ:=fun _ : Fin 2 ↦ Vec k 3) k 0)
  let β := f.comp (LinearMap.single (φ:=fun _ : Fin 2 ↦ Vec k 3) k 1)
  have sum (A : Matrix (Fin 2) (Fin 3) k) : f A=α (A 0)+β (A 1) := by
    have split : A=Pi.single 0 (A 0)+Pi.single 1 (A 1) := by
      funext i
      change A i=(Pi.single 0 (A 0) : Fin 2 → Vec k 3) i+(Pi.single 1 (A 1) : Fin 2 → Vec k 3) i
      fin_cases i <;> simp [Pi.single_apply]
    exact (congrArg f split).trans (f.map_add ..)
  have image (A : Matrix (Fin 2) (Fin 3) k) : A∈H.range ↔ α (A 0)+β (A 1)=0 := by rw [eq,←sum]; rfl
  have bb : β≠0 := by
    intro z
    have aa : α≠0 := by intro h; apply nf; ext A; simp [sum,h,z]
    exact noRankOneMatrixNormal prime span H rank 1 0 (Or.inl one_ne_zero) α aa
      (fun A ↦ by simpa only [z,LinearMap.zero_apply,add_zero,one_mul,zero_mul] using image A)
  refine ⟨α,β,linearIndependent_fin2.mpr ⟨bb,?_⟩,fun x ↦ (image _).mp (LinearMap.mem_range_self H x)⟩
  intro s same
  change s • β=α at same
  exact noRankOneMatrixNormal prime span H rank s 1 (Or.inr one_ne_zero) β bb
    (fun A ↦ by simpa only [←same,LinearMap.smul_apply,smul_eq_mul,one_mul] using image A)

end DimensionGrowth
