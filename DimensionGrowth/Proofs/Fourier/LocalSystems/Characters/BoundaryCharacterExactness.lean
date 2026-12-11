/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Character bounds in a localization sequence with a fixed puncture.
In a boundary lift of a compact class, setting the value at that point to
zero uniquely removes the diagonal constants. -/

@[expose] public noncomputable section
namespace DimensionGrowth
open scoped Classical
variable {k I F V W : Type*} [AddCommGroup k] [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- Common eigenspace of the specified geometric pullbacks. -/
def pullbackCharacterSpace (χ : AddChar k F) (op : k → Module.End F V) : Submodule F V :=
  ⨅ a, Module.End.eigenspace (op a) (χ a)

theorem mem_pullbackCharacterSpace (χ : AddChar k F) (op : k → Module.End F V) (x : V) :
    x ∈ pullbackCharacterSpace χ op ↔ ∀ a, op a x = χ a • x := by
  simp only [pullbackCharacterSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

variable (χ : AddChar k F) (o : I) (u : k → I → I) (fixed : ∀ a, u a o = o)
  (op : k → Module.End F V) (ow : k → Module.End F W)
  (δ : (I → F) →ₗ[F] V) (toOrd : V →ₗ[F] W)
  (boundaryKer : ∀ h, δ h = 0 ↔ ∃ c, ∀ i, h i = c)
  (seq : Function.Exact δ toOrd)
  (bdDeck : ∀ a h, op a (δ h) = δ (h ∘ u a))
  (ordDeck : ∀ a x, toOrd (op a x) = ow a (toOrd x))
local notation "BE" => pullbackCharacterSpace χ (fun a ↦ LinearMap.funLeft F F (u a))
local notation "VE" => pullbackCharacterSpace χ op
local notation "WE" => pullbackCharacterSpace χ ow

include o boundaryKer in
/-- A boundary eigenclass that maps to zero is a constant eigenfunction. -/
private theorem boundaryLift_injective (non : χ ≠ 1) :
    Function.Injective (δ.domRestrict BE) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  obtain ⟨c,hc⟩ := (boundaryKer f.val).mp hf
  obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp non
  have eig := congrFun ((mem_pullbackCharacterSpace ..).mp f.property a) o
  change f.val (u a o) = χ a * f.val o at eig
  rw [hc,hc] at eig
  have zero : c = 0 := by
    by_contra hn
    exact ha ((mul_eq_right₀ hn).mp eig.symm)
  exact Subtype.ext (funext fun i ↦ (hc i).trans zero)

include fixed boundaryKer seq bdDeck in
/-- Every compact eigenclass that vanishes on the complete curve lifts to
a boundary eigenfunction. The puncture fixed by all pullbacks normalizes the lift. -/
theorem boundaryCharacter_lift {x : V} (eig : x ∈ VE) (van : toOrd x = 0) :
    ∃ h : BE, δ h.val = x := by
  obtain ⟨h,hx⟩ := (seq x).mp van
  let shift : I → F := fun _ ↦ h o
  let v := h - shift
  have zero : δ shift = 0 := (boundaryKer shift).mpr ⟨h o,fun _ ↦ rfl⟩
  have image : δ v = x := by rw [show v = h - shift from rfl,map_sub,zero,sub_zero,hx]
  have base : v o = 0 := sub_self _
  refine ⟨⟨v,(mem_pullbackCharacterSpace ..).mpr fun a ↦ ?_⟩,image⟩
  have diff : δ (v ∘ u a - χ a • v) = 0 := by
    rw [map_sub,map_smul,← bdDeck,image,(mem_pullbackCharacterSpace ..).mp eig a,sub_self]
  obtain ⟨b,hb⟩ := (boundaryKer _).mp diff
  have atBase := hb o
  change v (u a o) - χ a * v o = b at atBase
  rw [fixed,base,mul_zero,sub_zero] at atBase
  funext i
  exact sub_eq_zero.mp ((hb i).trans atBase.symm)

include fixed boundaryKer seq bdDeck ordDeck in
/-- The rank of compact characteristic cohomology is at most the complete
curve character rank plus the boundary character rank. -/
theorem compactCharacter_finrank_le_boundary_add_ordinary (non : χ ≠ 1)
    [Module.Finite F BE] [Module.Finite F WE] :
    Module.finrank F VE ≤ Module.finrank F BE + Module.finrank F WE := by
  let d : BE →ₗ[F] VE := (δ.domRestrict BE).codRestrict VE fun h ↦
    (mem_pullbackCharacterSpace ..).mpr fun a ↦ by
      change op a (δ h.val) = χ a • δ h.val
      have e := (mem_pullbackCharacterSpace ..).mp h.property a
      change h.val ∘ u a = χ a • h.val at e
      rw [bdDeck,e,map_smul]
  let t : VE →ₗ[F] WE := (toOrd.domRestrict VE).codRestrict WE fun x ↦
    (mem_pullbackCharacterSpace ..).mpr fun a ↦ by
      change ow a (toOrd x.val) = χ a • toOrd x.val
      rw [←ordDeck,(mem_pullbackCharacterSpace ..).mp x.property a,map_smul]
  have exactMap : Function.Exact d t := by
    intro x
    constructor
    · intro hx
      obtain ⟨v,hv⟩ := boundaryCharacter_lift χ o u fixed op δ toOrd boundaryKer seq bdDeck x.property (congrArg Subtype.val hx)
      exact ⟨v,Subtype.ext hv⟩
    · rintro ⟨v,rfl⟩
      exact Subtype.ext ((seq _).mpr ⟨v.val,rfl⟩)
  have inj : Function.Injective d := fun x y h ↦
    boundaryLift_injective χ o u δ boundaryKer non (congrArg Subtype.val h)
  have eq : LinearMap.ker t = LinearMap.range d := LinearMap.exact_iff.mp exactMap
  have : Module.Finite F t.ker := eq ▸ inferInstanceAs (Module.Finite F (LinearMap.range d))
  have e := t.quotKerEquivRange
  have : Module.Finite F (VE ⧸ t.ker) := Module.Finite.equiv e.symm
  have : Module.Finite F VE := Module.Finite.of_submodule_quotient t.ker
  have rank := t.finrank_range_add_finrank_ker
  rw [eq,LinearMap.finrank_range_of_inj inj] at rank
  have le := Submodule.finrank_le (LinearMap.range t)
  omega

end DimensionGrowth
