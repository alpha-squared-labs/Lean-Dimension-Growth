/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Veronese.VeroneseConeClosed
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import all DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane

/-! Extension of the five-coordinate inverse parametrization across its
exceptional chart, in the original ambient linear space. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.ScrollBlocks
variable {k : Type} [Field k] [IsAlgClosed k] {n v : ℕ}

theorem veronese_of_directrixChart {S : Set (Vec k (n+1))} (cl : algebraicSet S)
    (pr : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤)
    (T : Vec k (n+1) →ₗ[k] Vec k n) (onto : Function.Surjective T)
    (E : Vec k n ≃ₗ[k] (Vec k v × Vec k 5))
    (J : Vec k v × Vec k 6 →ₗ[k] Vec k (n+1))
    (image : ∀ (z : Vec k v) (A B C : k),J (z,![A^2,A*B,A*C,B^2,B*C,C^2])∈S)
    (chart : ∀ x∈S,(E (T x)).2 2≠0 → ∃ (z : Vec k v) (A B C : k),J (z,![A^2,A*B,A*C,B^2,B*C,C^2])=x) :
    veroneseCone S := by
  classical
  let l : Module.Dual k (Vec k (n+1)) :=
    (LinearMap.proj (2 : Fin 5)).comp ((LinearMap.snd k (Vec k v) (Vec k 5)).comp (E.toLinearMap.comp T))
  have value (x) : eval x (functionalPolynomial l)=(E (T x)).2 2 := eval_functionalPolynomial ..
  have nd : functionalPolynomial l∉vanishingIdeal k S := by
    intro van
    have sub : Submodule.span k S≤l.ker := Submodule.span_le.mpr (fun x hx ↦ show l x=0 from
      (eval_functionalPolynomial l x).symm.trans (van x hx))
    rw [span] at sub
    obtain ⟨x,eq⟩ := onto (E.symm (0,Pi.single 2 1))
    have h : (E (T x)).2 2=0 := sub (show x∈(⊤ : Submodule k _) from trivial)
    simp [eq] at h
  let V : Set (Vec k (n+1)) := {x | ∃ (z : Vec k v) (A B C : k),J (z,![A^2,A*B,A*C,B^2,B*C,C^2])=x}
  have eq : vanishingIdeal k V=vanishingIdeal k S := by
    apply le_antisymm _ (vanishingIdeal_anti_mono (by rintro _ ⟨z,A,B,C,rfl⟩;exact image z A B C))
    apply vanishingIdeal_le_prime_of_open _ pr _ nd
    intro x hx hx'
    exact chart x (cl ▸ hx) (value x ▸ hx')
  have inRange : V⊆J.range := by rintro _ ⟨z,A,B,C,rfl⟩;exact LinearMap.mem_range_self _ _
  have sub : S⊆J.range := by
    rw [←cl,←eq,←subspace_zeroLocus J.range]
    exact zeroLocus_anti_mono (vanishingIdeal_anti_mono inRange)
  have surj := LinearMap.range_eq_top.mp (top_unique (span ▸ Submodule.span_le.mpr sub))
  have dimensions : finrank k (Vec k v × Vec k 6)=finrank k (Vec k (n+1)) := by
    have dims := E.finrank_eq
    simp only [finrank_prod,finrank_fin_fun] at dims ⊢
    omega
  let H := LinearEquiv.ofBijective J ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimensions).mpr surj,surj⟩
  let X : Set (Vec k (n+1)) := {x | ∃ A B C : k,(H.symm x).2=![A^2,A*B,A*C,B^2,B*C,C^2]}
  have same : V=X := by
    ext x
    constructor
    · rintro ⟨z,A,B,C,rfl⟩
      exact ⟨A,B,C,congrArg Prod.snd (H.symm_apply_apply _)⟩
    · rintro ⟨A,B,C,coords⟩
      refine ⟨(H.symm x).1,A,B,C,?_⟩
      change H _=x
      rw [←coords,Prod.mk.eta,H.apply_symm_apply]
  have closed : algebraicSet X := veroneseFrame_algebraicSet H.symm
  exact ⟨v,H.symm,cl.symm.trans ((congrArg (zeroLocus k) (eq.symm.trans (congrArg (vanishingIdeal k) same))).trans closed)⟩

end DimensionGrowth.ScrollBlocks
