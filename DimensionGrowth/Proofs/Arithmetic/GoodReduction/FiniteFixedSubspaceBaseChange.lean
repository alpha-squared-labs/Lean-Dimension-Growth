/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.BoundaryCharacterExactness
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-! Scalar extension of common fixed spaces, and a character bound for a
finite subgroup on which the character is trivial. -/

@[expose] public noncomputable section
open scoped TensorProduct
namespace DimensionGrowth

variable {R : Type*} [Field R] (F : Type*) [Field F] [Algebra R F]
  {V : Type*} [AddCommGroup V] [Module R V] {I : Type*} [Finite I]

/-- Common fixed points of a finite family commute with extension of fields. -/
theorem finiteFixedSubspace_baseChange (T : I → Module.End R V) :
    (⨅ i, ((T i).baseChange F).fixedSubmodule) =
      (⨅ i, (T i).fixedSubmodule).baseChange F := by
  classical
  let := Fintype.ofFinite I
  let d := LinearMap.pi (fun i ↦ T i - LinearMap.id)
  let d' := LinearMap.pi (fun i ↦ (T i).baseChange F - LinearMap.id)
  let e := TensorProduct.piRight R F F (fun _ : I ↦ V)
  have comp : e.toLinearMap.comp (d.baseChange F) = d' := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c x
    funext i
    exact TensorProduct.tmul_sub c (T i x) x
  simp only [LinearMap.fixedSubmodule_eq_ker, ← LinearMap.ker_pi]
  change LinearMap.ker d' = (LinearMap.ker d).baseChange F
  rw [← comp, LinearEquiv.ker_comp, LinearMap.ker_baseChange_of_flat]

/-- The map into the extended ambient space identifies the scalar extension
of the fixed space with the fixed space of the extended operators. -/
def finiteFixedSubspaceBaseChangeEquiv (T : I → Module.End R V) :
    F ⊗[R] ↥(⨅ i, (T i).fixedSubmodule) ≃ₗ[F]
      ↥(⨅ i, ((T i).baseChange F).fixedSubmodule) :=
  (Submodule.toBaseChange.toLinearEquiv F _).trans
    (LinearEquiv.ofEq _ _ (finiteFixedSubspace_baseChange F T).symm)

/-- Scalar extension preserves the dimension of the common fixed space. -/
theorem finiteFixedSubspace_baseChange_finrank (T : I → Module.End R V) :
    Module.finrank F ↥(⨅ i, ((T i).baseChange F).fixedSubmodule) =
      Module.finrank R ↥(⨅ i, (T i).fixedSubmodule) :=
  (finiteFixedSubspaceBaseChangeEquiv F T).finrank_eq.symm.trans Module.finrank_baseChange

variable {G : Type*} [AddCommGroup G]

/-- Eigenvectors of a character are fixed by every operator on which that
character takes the value one. -/
theorem pullbackCharacter_le_fixedFamily {U J : Type*} [AddCommGroup U] [Module F U]
    (χ : AddChar G F) (T : G → Module.End F U) (j : J → G) (ht : ∀ i, χ (j i) = 1) :
    pullbackCharacterSpace χ T ≤ ⨅ i, (T (j i)).fixedSubmodule := by
  intro x hx
  refine (Submodule.mem_iInf _).mpr fun i ↦ LinearMap.mem_fixedSubmodule_iff.mpr ?_
  simpa only [ht i, one_smul] using (mem_pullbackCharacterSpace ..).mp hx (j i)

/-- If a character is trivial on the selected operators, its common eigenspace
after extension embeds in their extended fixed space. -/
theorem pullbackCharacter_finrank_le_fixedFamily (χ : AddChar G F) (T : G → Module.End R V)
    (j : I → G) (ht : ∀ i, χ (j i) = 1) [Module.Finite R ↥(⨅ i, (T (j i)).fixedSubmodule)] :
    Module.finrank F (pullbackCharacterSpace χ (fun a ↦ (T a).baseChange F)) ≤
      Module.finrank R ↥(⨅ i, (T (j i)).fixedSubmodule) := by
  let W := ⨅ i, ((T (j i)).baseChange F).fixedSubmodule
  have incl := pullbackCharacter_le_fixedFamily F χ (fun a ↦ (T a).baseChange F) j ht
  have : Module.Finite F W :=
    Module.Finite.equiv (finiteFixedSubspaceBaseChangeEquiv F (fun i ↦ T (j i)))
  exact (Submodule.finrank_mono incl).trans_eq (finiteFixedSubspace_baseChange_finrank F _)

/-- A character trivial on a finite subgroup has multiplicity at most the
dimension of that subgroup's fixed space over the original coefficient field. -/
theorem pullbackCharacter_finrank_le_fixedSubgroup (χ : AddChar G F) (T : G → Module.End R V)
    (H : AddSubgroup G) [Finite H] (ht : ∀ a : H, χ a.val = 1)
    [Module.Finite R ↥(⨅ a : H, (T a.val).fixedSubmodule)] :
    Module.finrank F (pullbackCharacterSpace χ (fun a ↦ (T a).baseChange F)) ≤
      Module.finrank R ↥(⨅ a : H, (T a.val).fixedSubmodule) :=
  pullbackCharacter_finrank_le_fixedFamily F χ T (fun a : H ↦ a.val) ht

/-- Restriction from a quotient identifies the specified character spaces
after extension of fields when its image over the original field is the fixed
space of the finite kernel. The downstairs character is pulled back along
the quotient map, and restriction commutes with the specified operators. -/
def pullbackCharacter_baseChangeQuotientEquiv {Q W : Type*} [AddCommGroup Q]
    [AddCommGroup W] [Module R W] (q : G →+ Q) [Finite q.ker] (onto : Function.Surjective q)
    (ψ : AddChar Q F) (T : G → Module.End R V) (S : Q → Module.End R W)
    (res : W →ₗ[R] V) (inj : Function.Injective res)
    (im : res.range = ⨅ a : q.ker, (T a.val).fixedSubmodule)
    (deck : ∀ a, (T a).comp res = res.comp (S (q a))) :
    pullbackCharacterSpace ψ (fun b ↦ (S b).baseChange F) ≃ₗ[F]
      pullbackCharacterSpace (ψ.compAddMonoidHom q) (fun a ↦ (T a).baseChange F) := by
  let r := res.baseChange F
  have injF : Function.Injective r := LinearMap.ker_eq_bot.mp (by
    rw [LinearMap.ker_baseChange_of_flat, LinearMap.ker_eq_bot.mpr inj, Submodule.baseChange_bot])
  have commute (a : G) (x : F ⊗[R] W) :
      (T a).baseChange F (r x) = r ((S (q a)).baseChange F x) := by
    have eq := congrArg (LinearMap.baseChange F) (deck a)
    simp only [LinearMap.baseChange_comp] at eq
    exact DFunLike.congr_fun eq x
  let down := pullbackCharacterSpace ψ (fun b ↦ (S b).baseChange F)
  let up := pullbackCharacterSpace (ψ.compAddMonoidHom q) (fun a ↦ (T a).baseChange F)
  let lift : down →ₗ[F] up := (r.domRestrict down).codRestrict up fun x ↦
    (mem_pullbackCharacterSpace ..).mpr fun a ↦ by
      change (T a).baseChange F (r x.val) = ψ (q a) • r x.val
      rw [commute, (mem_pullbackCharacterSpace ..).mp x.property (q a), map_smul]
  apply LinearEquiv.ofBijective lift
  refine ⟨fun x y eq ↦ Subtype.ext (injF (congrArg Subtype.val eq)), ?_⟩
  intro y
  have image : r.range = ⨅ a : q.ker, ((T a.val).baseChange F).fixedSubmodule := by
    rw [LinearMap.range_baseChange, im, ← finiteFixedSubspace_baseChange]
  have mem : y.val ∈ r.range := by
    rw [image]
    exact pullbackCharacter_le_fixedFamily F _ _ (fun a : q.ker ↦ a.val)
      (fun a ↦ by simp [show q a.val = 0 from a.property]) y.property
  obtain ⟨x, hx⟩ := mem
  refine ⟨⟨x, (mem_pullbackCharacterSpace ..).mpr fun b ↦ ?_⟩, Subtype.ext hx⟩
  obtain ⟨a, rfl⟩ := onto b
  apply injF
  rw [map_smul, ← commute, hx]
  exact (mem_pullbackCharacterSpace ..).mp y.property a

end DimensionGrowth
