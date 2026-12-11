/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.FourOutputRadialModel
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! The scalar-fibre hypotheses for any basis of the binary quadratic
forms over the original residue field. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

theorem binaryQuadricBasis_projective (Q : Fin 3 → Poly k 2) (quad : ∀ i, (Q i).IsHomogeneous 2)
    (indep : LinearIndependent k Q) :
    let H (x : Vec k 2) (i : Fin 3) := eval x (Q i)
    (∀ (a : k) x, H (a • x) = a^2 • H x) ∧ (∀ x, H x = 0 ↔ x = 0) ∧
    ∀ x y, H x ∈ k ∙ H y → x ∈ k ∙ y := by
  classical
  intro H
  let W := homogeneousSubmodule (Fin 2) k 2
  let A := Submodule.span k (Set.range Q)
  have inc : A ≤ W := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact quad i)
  have equal : A = W := Submodule.eq_of_le_of_finrank_eq inc (by
    rw [show A = Submodule.span k (Set.range Q) from rfl,finrank_span_eq_card indep,Fintype.card_fin,
      show W = homogeneousSubmodule (Fin 2) k 2 from rfl,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,
      Fintype.card_fin,Nat.multichoose_eq]
    decide)
  have preserve (c : k) (x y : Vec k 2) (same : c • H y = H x) (P : Poly k 2) (hom : P.IsHomogeneous 2) :
      c*eval y P = eval x P := by
    have mem : P ∈ A := equal ▸ hom
    clear hom
    induction mem using Submodule.span_induction with
    | mem P h =>
      obtain ⟨i,rfl⟩ := h
      exact congrFun same i
    | zero => simp
    | add u v hu hv a b => rw [map_add,map_add,mul_add,a,b]
    | smul r u hu a =>
      simp only [smul_eq_C_mul,map_mul,eval_C]
      rw [←mul_assoc,mul_comm c r,mul_assoc,a]
  have square (c : k) (x y : Vec k 2) (same : c • H y = H x) (i : Fin 2) : c*(y i)^2 = (x i)^2 := by
    simpa using preserve c x y same (X i^2) (isHomogeneous_X_pow ..)
  have zero (x : Vec k 2) : H x = 0 ↔ x = 0 := by
    constructor
    · intro hx
      funext i
      have b := square 0 x x (by rw [zero_smul,hx]) i
      exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by simpa using b.symm)
    · rintro rfl
      funext i
      change eval 0 (Q i) = 0
      rw [eval_zero]
      exact (quad i).coeff_eq_zero (d := 0) (by simp)
  refine ⟨fun a x ↦ funext (fun i ↦ (quad i).eval_smul a x),zero,?_⟩
  rintro x y hx
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hx
  by_cases ny : y = 0
  · have xz : x = 0 := (zero x).mp (by rw [←hc,(zero y).mpr ny,smul_zero])
    rw [xz]; exact Submodule.zero_mem _
  obtain ⟨i,ni⟩ := Function.ne_iff.mp ny
  change y i ≠ 0 at ni
  by_cases nx : x i = 0
  · have cc : c = 0 := by simpa [nx,ni] using square c x y hc i
    have xz : x = 0 := (zero x).mp (by rw [←hc,cc,zero_smul])
    rw [xz]; exact Submodule.zero_mem _
  refine Submodule.mem_span_singleton.mpr ⟨x i/y i,?_⟩
  funext j
  change x i/y i*y j = x j
  have mixed : c*(y i*y j) = x i*x j := by
    simpa using preserve c x y hc (X i*X j) ((isHomogeneous_X k i).mul (isHomogeneous_X k j))
  have det : x i*(x i*y j - x j*y i) = 0 := by
    linear_combination (y i)*mixed - (y j)*(square c x y hc i)
  have prop := sub_eq_zero.mp ((mul_eq_zero.mp det).resolve_left nx)
  field_simp
  linear_combination prop

/-- The unmasked residual estimate uses precisely a basis of binary
quadratics and a nonzero ternary leading form in the rational flag. -/
theorem fourNormalSingle_fourOutputBinaryBasis [Fintype k] (E : Endpoint k 8 4 4)
    (e : Vec k 8 ≃ₗ[k] (Vec k 3 × Vec k (3+2))) (entire : ∀ z : Vec k 8, geomGrid E.openSet z)
    (Q : Fin 3 → Poly k 2) (quad : ∀ i, (Q i).IsHomogeneous 2) (indep : LinearIndependent k Q)
    (G : Poly k (3+2)) (hom : G.IsHomogeneous 3) (top : freezeTrailing (m := 3) (0 : Vec k 2) G ≠ 0)
    (form : ∀ a x, eval (e.symm (a,x)) E.F = dot a (fun i ↦ eval (back x) (Q i))+eval x G)
    (ψ : AddChar k ℂ) (nontriv : ψ ≠ 1) (freq : Vec k 8) :
    ‖E.original ψ 0 freq false‖ ≤ 4*residueSize k^5 := by
  obtain ⟨scale,zero,projective⟩ := binaryQuadricBasis_projective Q quad indep
  exact fourNormalSingle_fourOutputRadial E e entire _ scale zero projective G hom top form ψ nontriv freq

end DimensionGrowth
