/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseZeroCentreRatio
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseZeroCentreRatio
import Mathlib.FieldTheory.Finite.Basic

/-! At most three fixed `Claim.cubicRatio` fibres suffice as U varies on the original
finite field. Scaling the essential spatial variables preserves the two
ratio punctures and the actual frequency on the ratio line. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

theorem planeBase_threeCubeClasses :
    ∃ t : Fin 3 → k, (∀ i,t i≠0) ∧ ∀ U : k,U≠0 → ∃ i : Fin 3,∃ s : k,s≠0 ∧ U=t i*s^3 := by
  obtain ⟨g,gen⟩ := IsCyclic.exists_monoid_generator (α:=kˣ)
  refine ⟨fun i ↦ (g:k)^i.val,fun i ↦ pow_ne_zero _ g.ne_zero,?_⟩
  intro U nz
  obtain ⟨a,ha⟩ := gen (Units.mk0 U nz)
  change g^a=Units.mk0 U nz at ha
  have eq : (g:k)^a=U := by simpa using congrArg Units.val ha
  refine ⟨⟨a%3,Nat.mod_lt _ (by decide)⟩,(g:k)^(a/3),pow_ne_zero _ g.ne_zero,?_⟩
  rw [←eq,←pow_mul,←pow_add]
  congr 1
  change a=a%3+(a/3)*3
  omega

theorem planeBase_ratioCubeScale (C : Poly k m) (hC : C.IsHomogeneous 3) (U s : k) (nz : s≠0)
    (l : Vec k m) (κ : k) (ψ : AddChar k ℂ) :
    extensionSum (ratioPhase C (U*s^3)) (Algebra.ofId k (Alg k)) ψ (Fin.snoc l κ)=
      extensionSum (ratioPhase C U) (Algebra.ofId k (Alg k)) ψ (Fin.snoc (s⁻¹ • l) κ) := by
  rw [←groundRatioSum,←groundRatioSum]
  apply Finset.sum_congr rfl
  intro r _
  let e := LinearEquiv.smulOfUnit (M:=Vec k m) (R:=k) (Units.mk0 s nz)
  conv_rhs => rw [←e.toEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  apply congrArg ψ
  change _=U/(r*(1-r))*eval (s • z) C+(s⁻¹ • l) ⬝ᵥ (s • z)-κ*r
  rw [hC.eval_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  dsimp only [dot,dotProduct]
  field_simp

end DimensionGrowth
