/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilTwistedDualStalk
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The three nonzero two-torsion points form a permutation representation.
In characteristic two its augmentation summand splits equivariantly: the
canonical map takes the basis vector of a nonzero point P to (1,P).
There is no division by the order of a Galois splitting cover. -/

@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth.ModTwoTorsionPermutation
open Module
local notation "R" => ZMod 2
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {I : Type} (point : I → V)

def incidence : (I →₀ R) →ₗ[R] R × V := Finsupp.linearCombination R (fun i ↦ ((1:R),point i))

@[simp] theorem incidence_basis (i : I) : incidence point (Finsupp.single i (1:R)) = (1,point i) := by
  simp [incidence]

/-- A rank-two binary vector space plus its trivial line is exactly the
permutation module on its three nonzero vectors. -/
theorem incidence_bijective [Fintype I] (three : Fintype.card I = 3)
    (b : Basis (Fin 2) R V) (points : ∀ v : V, v ≠ 0 → ∃ i, point i = v) :
    Function.Bijective (incidence point) := by
  let : Module.Finite R V := Module.Finite.of_basis b
  let W := LinearMap.range (incidence point)
  have generator (v : V) (nz : v ≠ 0) : ((1:R),v) ∈ W := by
    obtain ⟨i,rfl⟩ := points v nz
    exact ⟨_,incidence_basis point i⟩
  have nz : b 0 + b 1 ≠ 0 := by
    intro eq
    have h := congrArg (fun v : V ↦ b.repr v 0) eq
    simp at h
  have unit : ((1:R),(0:V)) ∈ W := by
    have h := W.add_mem (W.add_mem (generator (b 0) (b.ne_zero 0)) (generator (b 1) (b.ne_zero 1)))
      (generator (b 0 + b 1) nz)
    simpa only [Prod.mk_add_mk,ZModModule.add_self,zero_add] using h
  have vectors (v : V) : ((0:R),v) ∈ W := by
    by_cases hz : v = 0
    · subst v
      exact W.zero_mem
    · simpa only [Prod.mk_add_mk,ZModModule.add_self,zero_add] using W.add_mem unit (generator v hz)
  have surj : Function.Surjective (incidence point) := by
    rintro ⟨a,v⟩
    have h : (a,(0:V)) ∈ W := by simpa using W.smul_mem a unit
    exact (show (a,v) ∈ W by simpa using W.add_mem h (vectors v))
  have dim : finrank R (I →₀ R) = finrank R (R × V) := by
    rw [finrank_finsupp_self,three,finrank_prod,finrank_self,finrank_eq_card_basis b,Fintype.card_fin]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr surj,surj⟩

def incidenceEquiv [Fintype I] (three : Fintype.card I = 3) (b : Basis (Fin 2) R V)
    (points : ∀ v : V, v ≠ 0 → ∃ i, point i = v) : (I →₀ R) ≃ₗ[R] R × V :=
  LinearEquiv.ofBijective (incidence point) (incidence_bijective point three b points)

/-- Functoriality under any map of labelled fibres, in particular under
automorphisms of the geometric point. -/
theorem incidence_natural {V' : Type} [AddCommGroup V'] [Module (ZMod 2) V'] {J : Type} (point' : J → V')
    (s : I → J) (g : V →ₗ[R] V') (moves : ∀ i, point' (s i) = g (point i)) :
    (incidence point').comp (Finsupp.lmapDomain R R s) =
      ((LinearMap.id : R →ₗ[R] R).prodMap g).comp (incidence point) := by
  apply Finsupp.lhom_ext'
  intro i
  apply LinearMap.ext_ring
  simp [moves]

end DimensionGrowth.ModTwoTorsionPermutation
