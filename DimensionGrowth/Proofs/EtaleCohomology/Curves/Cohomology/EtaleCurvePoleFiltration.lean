/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Divisors.EtaleCurveDivisorSections

/-! The pole divisor of a nonconstant parameter dominates every divisor
up to a principal translate and a positive multiple. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Module
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections

variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C]
  (f : C ⟶ Spec (.of k)) [LocallyOfFiniteType f] (dim : topologicalKrullDim C = 1)
  (regular : ∀ x : closedPoints C, IsDiscreteValuationRing (C.presheaf.stalk x.val))

include regular in
/-- The complete linear system of the pole divisor of a nonconstant function
contains a member through every closed point. -/
theorem ordinaryPoleDivisor_has_member_through (t : Additive C.functionFieldˣ)
    (nc : t.toMul.val ∉ Set.range (EtaleField.functionFieldConstants f)) (o : closedPoints C) :
    ∃ a, WeilDivisor.ofPoint o ≤ (ordinaryClosedPrincipalDivisor C dim t)⁻ +
      ordinaryClosedPrincipalDivisor C dim a := by
  by_contra! missing
  let p := ordinaryClosedPrincipalDivisor C dim
  apply nc
  apply ordinarySection_constant_of_no_member_through f dim regular (p t)⁻ o (negPart_nonneg _) missing t
  apply (WeilDivisor.nonneg_iff _).mpr
  intro x
  rw [WeilDivisor.coeff_add,WeilDivisor.coeff_negPart]
  change 0 ≤ max (-(p t).coeff x) 0 + (p t).coeff x
  omega

include regular in
/-- Clear all finite poles of a divisor by translates of the parameter. -/
theorem ordinaryDivisor_le_multiple_pole_add_principal (t : Additive C.functionFieldˣ)
    (nc : t.toMul.val ∉ Set.range (EtaleField.functionFieldConstants f)) (D : WeilDivisor (closedPoints C)) :
    ∃ (N : ℕ) (a : Additive C.functionFieldˣ),
      D ≤ N • (ordinaryClosedPrincipalDivisor C dim t)⁻ + ordinaryClosedPrincipalDivisor C dim a := by
  let p := ordinaryClosedPrincipalDivisor C dim
  let F := (p t)⁻
  apply WeilDivisor.induction_add_ofPoint
    (P := fun D ↦ ∃ (N : ℕ) (a : Additive C.functionFieldˣ), D ≤ N • F + p a) _ _ D
  · exact ⟨0,0,by simp⟩
  intro E x
  constructor
  · rintro ⟨N,a,h⟩
    exact ⟨N,a,(le_add_of_nonneg_right (WeilDivisor.ofPoint_nonneg x)).trans h⟩
  · rintro ⟨N,a,h⟩
    obtain ⟨b,hb⟩ := ordinaryPoleDivisor_has_member_through f dim regular t nc x
    refine ⟨N+1,a+b,?_⟩
    calc
      E + WeilDivisor.ofPoint x ≤ (N • F + p a) + (F + p b) := add_le_add h hb
      _ = (N+1) • F + p (a+b) := by rw [succ_nsmul,map_add]; abel

section WeakRiemann
variable [IsProper f] [Algebra k C.functionField]
  (scalars : algebraMap k C.functionField = EtaleField.functionFieldConstants f)

omit [LocallyOfFiniteType f] in
include regular scalars in
/-- A linear family with the expected growth in the pole filtration supplies
a uniform degree threshold for effectivity, for all divisors on this curve. -/
theorem ordinaryDivisor_effective_of_pole_filtration
    (t : Additive C.functionFieldˣ) (nc : t.toMul.val ∉ Set.range (EtaleField.functionFieldConstants f))
    (H : WeilDivisor (closedPoints C)) (hH : 0 ≤ H)
    (growth : ∀ N : ℕ, ∃ U : Submodule k C.functionField, FiniteDimensional k U ∧
      (N : ℤ) * WeilDivisor.degree (ordinaryClosedPrincipalDivisor C dim t)⁻ ≤ finrank k U ∧
      ordinarySectionBounds (H + N • (ordinaryClosedPrincipalDivisor C dim t)⁻) U)
    (D : WeilDivisor (closedPoints C)) (high : WeilDivisor.degree H < WeilDivisor.degree D) :
    ∃ b, 0 ≤ D + ordinaryClosedPrincipalDivisor C dim b := by
  classical
  let p := ordinaryClosedPrincipalDivisor C dim
  let F := (p t)⁻
  obtain ⟨N,a,ha⟩ := ordinaryDivisor_le_multiple_pole_add_principal f dim regular t nc D
  let B := H + N • F
  let E := B - (D - p a)
  have effective : 0 ≤ E := sub_nonneg.mpr ((sub_le_iff_le_add.mpr ha).trans (le_add_of_nonneg_left hH))
  obtain ⟨U,fd,size,bound⟩ := growth N
  obtain ⟨V,_,finite,ranks,sections⟩ := ordinarySectionBounds_sub_effective f scalars regular B E effective U bound
  have de : WeilDivisor.degree E = WeilDivisor.degree H + (N:ℤ)*WeilDivisor.degree F - WeilDivisor.degree D := by
    simp [E,B,p,properCurve_principalDivisor_degree f dim regular]
  change (N:ℤ) * WeilDivisor.degree F ≤ finrank k U at size
  have nz : 0 < finrank k V := by omega
  have nonzero : Nontrivial V := Module.nontrivial_of_finrank_pos nz
  obtain ⟨v,nv⟩ := exists_ne (0 : V)
  have hn : (v : C.functionField) ≠ 0 := fun eq ↦ nv (Subtype.ext eq)
  let w : Additive C.functionFieldˣ := Additive.ofMul (Units.mk0 v hn)
  have ev : B - E = D - p a := by dsimp only [E]; abel
  refine ⟨w-a,(WeilDivisor.nonneg_iff _).mpr fun x ↦ ?_⟩
  have h := sections v v.property hn x
  rw [ev,WeilDivisor.coeff_sub] at h
  rw [map_sub,WeilDivisor.coeff_add,WeilDivisor.coeff_sub,ordinaryClosedPrincipalDivisor_coeff]
  change 0 ≤ D.coeff x + (C.ord v.val x.val - (p a).coeff x)
  omega

end WeakRiemann
end DimensionGrowth.EtaleCompactSections
