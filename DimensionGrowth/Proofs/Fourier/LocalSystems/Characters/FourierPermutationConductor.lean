/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveLowerConductor
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveLowerConductor
import Mathlib.GroupTheory.GroupAction.Quotient

/-! For a permutation local system the lower-numbering conductor uses
only the orbits of the ramification groups on the original set of
sheets. This works over finite coefficient fields in wild characteristic
without dividing by the order of a monodromy group. -/
public noncomputable section
open Module
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity FixedSquareEllipticOpen
open scoped ENNReal Classical WithZero
set_option quotPrecheck false

variable (S G X : Type) [Field S] [Group G] [MulAction G X]

/-- Action on functions on a set of sheets. -/
def sheetPermutationAction : Representation S G (X → S) where
  toFun g := { toFun := fun f x ↦ f (g⁻¹ • x), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext f x; change f ((1:G)⁻¹ • x) = f x; simp
  map_mul' g h := by ext f x; change f ((g*h)⁻¹ • x) = f (h⁻¹ • (g⁻¹ • x)); simp [mul_smul]

variable {S G X} {V : Type} [AddCommGroup V] [Module S V] (τ : Representation S G V)
    (e : V ≃ₗ[S] (X → S)) (action : ∀ g v x, e (τ g v) x = e v (g⁻¹ • x)) (I : Subgroup G)
local notation "Orbits" => Quotient (MulAction.orbitRel I X)
local notation "Fix" => Representation.invariants (τ.comp I.subtype)

/-- Fixed vectors are exactly the functions on the inertia orbits, including
when the residue characteristic divides the number of sheets. -/
def permutationInvariantsOnOrbits : (Fix) ≃ₗ[S] (Orbits → S) := by
  let hconst (v : Fix) (x y : X) (h : MulAction.orbitRel I X x y) : e v.val x = e v.val y := by
    obtain ⟨g,hg⟩ := h
    have fix : τ (g⁻¹:I).val v.val = v.val := v.property (g⁻¹:I)
    have comp := action (g⁻¹:I).val v.val y
    rw [fix] at comp
    rw [← hg]
    change e v.val (g.val • y) = e v.val y
    simpa using comp.symm
  let lift (v : Fix) : Orbits → S := Quotient.lift (e v.val) (hconst v)
  let descend (w : Orbits → S) := e.symm (fun x ↦ w (Quotient.mk (MulAction.orbitRel I X) x))
  have fixed (w : Orbits → S) : descend w ∈ Fix := by
    intro g
    apply e.injective
    funext x
    rw [show (τ.comp I.subtype) g = τ g.val from rfl,action]
    simp only [descend,LinearEquiv.apply_symm_apply]
    exact congrArg w (Quotient.sound (show MulAction.orbitRel I X (g.val⁻¹ • x) x from ⟨g⁻¹,rfl⟩))
  exact {
    toFun := lift
    invFun := fun w ↦ ⟨descend w,fixed w⟩
    left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.val)
    right_inv := fun w ↦ funext fun x ↦ Quotient.inductionOn x (fun x ↦ congrFun (e.apply_symm_apply _) x)
    map_add' := fun v w ↦ funext fun x ↦ Quotient.inductionOn x (fun x ↦ congrFun (e.map_add v.val w.val) x)
    map_smul' := fun c v ↦ funext fun x ↦ Quotient.inductionOn x (fun x ↦ congrFun (e.map_smul c v.val) x) }

include e action in
theorem inertiaFixedCodim_eq_sheetOrbitDefect [Finite X] :
    inertiaFixedCodim τ I = Nat.card X - Nat.card (Orbits) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite (Orbits)
  unfold inertiaFixedCodim
  rw [e.finrank_eq,(permutationInvariantsOnOrbits τ e action I).finrank_eq]
  simp [Nat.card_eq_fintype_card]

include e action in
/-- For a Galois fibre, inertia orbits are the cosets of the subgroup. -/
theorem inertiaFixedCodim_torsor [Finite X] [MulAction.IsPretransitive G X]
    [IsCancelSMul G X] (x : X) :
    inertiaFixedCodim τ I = Nat.card X - I.index := by
  rw [inertiaFixedCodim_eq_sheetOrbitDefect τ e action]
  exact congrArg (Nat.card X - ·)
    (Nat.card_congr (MulAction.equivSubgroupOrbitsQuotientGroup x I))

variable {F N : Type} [Field F] [Field N] [Algebra F N]
    {X₀ : Type} [MulAction (Gal(N/F)) X₀] [Finite X₀]
    (w : Valuation N ℤᵐ⁰) (ρ : Representation S (Gal(N/F)) V)
    (b : V ≃ₗ[S] (X₀ → S)) (perm : ∀ g v x, b (ρ g v) x = b v (g⁻¹ • x))
local notation "H" i:arg => lowerGroup F w i
include b perm in
open TauCeti.IsLocalRing in
theorem lowerConductorSum_permutation (m : ℕ) :
    lowerConductorSum w ρ m = ∑ i ∈ Finset.range m,
      ((Nat.card X₀ - Nat.card (Quotient (MulAction.orbitRel (H (i+1)) X₀)) : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal ((Nat.card (ramificationGroup (w.valuationSubring.decompositionSubgroup F) w.valuationSubring (i+1:ℕ)) : ℝ) /
        Nat.card (ramificationGroup (w.valuationSubring.decompositionSubgroup F) w.valuationSubring 0)) := by
  unfold lowerConductorSum
  simp only [inertiaFixedCodim_eq_sheetOrbitDefect ρ b perm]

end DimensionGrowth.Fourier
