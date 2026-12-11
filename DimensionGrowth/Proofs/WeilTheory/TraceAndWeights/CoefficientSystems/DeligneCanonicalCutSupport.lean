/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalSupportCut
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiMarkedInterior
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiMarkedInterior

/-! The specified tree selects exactly the original constructible locus
on the entire affine spectrum after the ambient-dimension number of cuts. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial Topology
open scoped Classical
namespace DimensionGrowth.Deligne
open BettiPhaseGraph CurveMarkedIdeal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {n : ℕ}
local notation "P" => Poly K n
local notation "A" => PrimeSpectrum (P)
local notation "cl" T:arg => zeroLocus K (vanishingIdeal K T)

private theorem pointExterior (T : Set (Vec K n)) (x : Vec K n) :
    parameterPoint (aeval x) ∈ (supportExterior K T).1 ↔ x ∉ cl T := by
  change (¬ (vanishingIdeal K T).comap (MvPolynomial.map (algebraMap K K)) ≤ _) ↔ _
  rw [Algebra.algebraMap_self,show MvPolynomial.map (σ := Fin n) (RingHom.id K) = RingHom.id _ from RingHom.ext MvPolynomial.map_id,Ideal.comap_id]
  rfl

private theorem layer_shift (S : Set (Vec K n)) (d : ℕ) :
    supportLayerRemainder S (d+1) = supportLayerRemainder (supportRemainder S) d := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg supportRemainder ih

private theorem layer_subset (S : Set (Vec K n)) (d : ℕ) : supportLayerRemainder S d ⊆ S := by
  induction d with
  | zero => exact Set.Subset.rfl
  | succ d ih => exact fun _ h ↦ ih h.1

theorem canonicalSupportCut_coordinate (S : Set (Vec K n)) (d : ℕ) (x : Vec K n) :
    parameterPoint (aeval x) ∈ (canonicalSupportCut K S d).support ↔ x ∈ S ∧ x ∉ supportLayerRemainder S d := by
  induction d generalizing S with
  | zero => simp [canonicalSupportCut,OpenClosedCut.support,supportLayerRemainder]
  | succ d ih =>
    have subsetZ : x ∈ S → x ∈ cl S := fun hx ↦ zeroLocus_vanishingIdeal_le S hx
    have subsetB : x ∈ cl S → x ∉ S → x ∈ cl ((cl S) \ S) := fun yes no ↦
      zeroLocus_vanishingIdeal_le _ ⟨yes,no⟩
    have tail : x ∈ supportLayerRemainder (supportRemainder S) d → x ∈ S ∧ x ∈ cl ((cl S) \ S) :=
      fun yes ↦ layer_subset _ d yes
    simp only [canonicalSupportCut,OpenClosedCut.support,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,
      Set.mem_empty_iff_false,Set.mem_univ,ih,layer_shift,supportRemainder]
    let p : Spec (.of P) := parameterPoint (aeval x)
    have outer : p ∈ (supportExterior K S : Set (Spec (.of P))) ↔ x ∉ cl S := pointExterior S x
    have inner : p ∈ (supportExterior K ((cl S) \ S) : Set (Spec (.of P))) ↔ x ∉ cl ((cl S) \ S) :=
      pointExterior _ x
    rw [show parameterPoint (aeval x) = p from rfl,outer,inner]
    unfold supportRemainder at tail
    tauto

private theorem cut_constructible (T : OpenClosedCut (Spec (.of P))) : IsConstructible T.support := by
  induction T with
  | retain => exact IsConstructible.univ
  | discard => exact IsConstructible.empty
  | branch O l r hl hr =>
    have op := (TopologicalSpace.NoetherianSpace.isCompact O.1).isConstructible O.isOpen
    exact (op.inter hl).union (op.compl.inter hr)

/-- Agreement on every prime, including all generic points of the successive
boundary strata. -/
theorem canonicalSupportCut_eq [IsAlgClosed K] (S : Set (Vec K n)) (cx : ∃ b, complexity S b)
    (W : Set A) (cons : IsConstructible W) (pts : ∀ x, parameterPoint (aeval x) ∈ W ↔ x ∈ S) :
    (canonicalSupportCut K S (n+1)).support = W := by
  let T := canonicalSupportCut K S (n+1)
  have pt (x : Vec K n) : parameterPoint (aeval x) ∈ T.support ↔ parameterPoint (aeval x) ∈ W := by
    rw [pts,canonicalSupportCut_coordinate,supportLayerRemainder_exhausts S cx]
    simp
  have included (U V : Set A) (u : IsConstructible U) (v : IsConstructible V)
      (incl : ∀ x, parameterPoint (aeval x) ∈ U → parameterPoint (aeval x) ∈ V) : U ⊆ V := by
    intro p hp
    by_contra bad
    obtain ⟨x,hx,no⟩ := closedWitness (u.sdiff v) ⟨p,hp,bad⟩
    exact no (incl x hx)
  exact (included _ _ (cut_constructible T) cons (fun x ↦ (pt x).mp)).antisymm
    (included _ _ cons (cut_constructible T) (fun x ↦ (pt x).mpr))

end DimensionGrowth.Deligne
