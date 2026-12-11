/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTameKernelDifferent

/-! Riemann--Hurwitz with an arbitrary finite boundary on the original
geometric projective line. Each wild point contributes the excess of
its different exponent over the tame exponent. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Curves Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier EtaleCompactSections.ParameterProjectiveLine Stacks.AlgebraicGeometry.ProjPolyChart CurveRamification
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {K : Type} [Field K] [IsAlgClosed K] {U V : Scheme.{0}}
    [irr : IrreducibleSpace U] (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j]
    (f : V ⟶ U) [IsFinite f] [Etale f] [conn : ConnectedSpace V]
    (C : CoverCompactification K (projToSpecCoeff K 1) j f)
local instance : IsIntegral (binaryProjectiveLine K) := lineIntegral K
local instance : IsProper (projToSpecCoeff K 1) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff K 1
local instance : Smooth (projToSpecCoeff K 1) := smooth_projToSpecCoeff K 1
local instance : IsCurve K (projToSpecCoeff K 1) := { topologicalKrullDim_eq_one := lineDimension K }
local notation "d" => CoverCompactification.coverDegree j f C
local notation "r" => Nat.card (punctures K j)
local notation "s" => Nat.card {z : C.Vb // z ∉ Set.range C.j}
local notation "B" => C.finite_compl.toFinset

omit irr in
include conn in
theorem CoverCompactification.puncturedRiemannHurwitz [Finite (punctures K j)] :
    2 - 2 * (genus C.q : ℤ) - (s : ℤ) = (d : ℤ) * (2 - (r : ℤ)) -
      ∑ x ∈ B, ((differentMultiplicity C.fb x : ℤ) + 1 - index C.fb x) := by
  classical
  have bd : (s) = (B).card := by rw [←Set.ncard_eq_toFinset_card _ C.finite_compl]; exact Nat.card_coe_set_eq ((Set.range C.j)ᶜ)
  have dd := CoverCompactification.differentDegree_eq_boundarySum j f C
  have ie := CoverCompactification.boundaryIndexSum j f C
  have rh := CoverCompactification.riemannHurwitz_line j f C
  have a : (∑ x ∈ B,(differentMultiplicity C.fb x : ℤ)) = CoverCompactification.differentDegree j f C := by
    exact_mod_cast dd.symm
  have e : (∑ x ∈ B,(index C.fb x : ℤ)) = (r:ℤ) * d := by exact_mod_cast ie
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,a,e,Finset.sum_const,nsmul_eq_mul,mul_one,←bd]
  linarith only [rh]

omit irr in
include conn in
theorem CoverCompactification.puncturedRiemannHurwitz_tame [Finite (punctures K j)]
    (tame : ∀ x : C.Vb,x ∉ Set.range C.j → ¬ ringChar ((binaryProjectiveLine K).residueField (C.fb x)) ∣ index C.fb x) :
    2 - 2 * (genus C.q : ℤ) - (s : ℤ) = (d : ℤ) * (2 - (r : ℤ)) := by
  have h := CoverCompactification.differentDegree_add_boundary_allTame j f C tame
  have hh : (CoverCompactification.differentDegree j f C : ℤ) + s = (r : ℤ)*d := by exact_mod_cast h
  linarith only [hh,CoverCompactification.riemannHurwitz_line j f C]

include conn irr in
/-- A connected tame cover of the line minus at most one point has
degree at most one. The assertion includes any chosen smooth compactification. -/
theorem CoverCompactification.degree_le_one_of_atMostOne_tame [Finite (punctures K j)]
    (few : r ≤ 1)
    (tame : ∀ x : C.Vb,x ∉ Set.range C.j → ¬ ringChar ((binaryProjectiveLine K).residueField (C.fb x)) ∣ index C.fb x) :
    d ≤ 1 := by
  have h := CoverCompactification.puncturedRiemannHurwitz_tame j f C tame
  have : Finite {z : C.Vb // z ∉ Set.range C.j} := C.finite_compl.to_subtype
  obtain ⟨t,onto,-⟩ := CoverCompactification.boundary_surjective j f C
  have hs := Nat.card_le_card_of_surjective t onto
  rcases Nat.eq_zero_or_pos (r) with zero|pos
  · rw [zero,Nat.cast_zero,sub_zero] at h
    omega
  · rw [show (r) = 1 by omega,Nat.cast_one] at h
    simp only [show (2:ℤ)-1=1 by decide,mul_one] at h
    omega

end DimensionGrowth.Fourier
