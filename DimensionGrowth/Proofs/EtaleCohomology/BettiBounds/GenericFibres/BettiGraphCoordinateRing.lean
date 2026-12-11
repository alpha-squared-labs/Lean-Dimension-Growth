/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPolynomialRepresentatives

/-! For a polynomial phase and unit, projection from the simultaneous graph is
an isomorphism of the reduced affine closures. It identifies the two polynomial
classes with the last two linear coordinates, independently of their degrees. -/

@[expose] public noncomputable section
open AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph
open FourierConstructibleCurve
set_option quotPrecheck false

variable {K : Type} [Field K] {n : ℕ} (S : Set (Vec K n)) (P Q : Poly K n)
local notation "G" => graph S (fun x ↦ eval x P) (fun x ↦ eval x Q)
local notation "I" => vanishingIdeal K S
local notation "J" => vanishingIdeal K G

def liftedCoordinates : Fin (n+2) → Poly K n := Fin.append X ![P,Q]

private theorem lifted_eval (x : Vec K n) : (fun i ↦ eval x (liftedCoordinates P Q i)) =
    sectionPoint (fun t ↦ eval t P) (fun t ↦ eval t Q) x := by
  funext i
  cases i using Fin.addCases with
  | left i => simp only [liftedCoordinates,sectionPoint,Fin.append_left,eval_X]
  | right i =>
    simp only [liftedCoordinates,sectionPoint,Fin.append_right]
    fin_cases i <;> rfl

theorem substitute_eval (x : Vec K n) (F : Poly K (n+2)) :
    eval x (aeval (liftedCoordinates P Q) F) =
      eval (sectionPoint (fun t ↦ eval t P) (fun t ↦ eval t Q) x) F := by
  change aeval (R := K) x (aeval (liftedCoordinates P Q) F) = _
  rw [comp_aeval_apply,aeval_eq_eval]
  exact congrArg (fun z ↦ eval z F) (lifted_eval P Q x)

/-- The ring map induced by the projection of the graph. -/
def projectionPull : fourierComponentRing S →ₐ[K] fourierComponentRing G :=
  Ideal.Quotient.liftₐ (I) ((Ideal.Quotient.mkₐ K (J)).comp (rename (Fin.castAdd 2))) fun F hf ↦ by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro y hy
    change eval y (rename _ F) = 0
    rw [eval_rename]
    exact hf _ hy.1

def sectionPull : fourierComponentRing G →ₐ[K] fourierComponentRing S :=
  Ideal.Quotient.liftₐ (J) ((Ideal.Quotient.mkₐ K (I)).comp (aeval (liftedCoordinates P Q))) fun F hf ↦ by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro x hx
    change eval x (aeval _ F) = 0
    rw [substitute_eval]
    exact hf _ (section_mem _ _ _ x hx)

/-- Coordinate algebra equivalence, oriented from the original closure to the graph. -/
def coordinateRingEquiv : fourierComponentRing S ≃ₐ[K] fourierComponentRing G := by
  apply AlgEquiv.ofAlgHom (projectionPull S P Q) (sectionPull S P Q)
  · apply AlgHom.ext
    intro a
    obtain ⟨F,rfl⟩ := Ideal.Quotient.mk_surjective a
    apply Ideal.Quotient.eq.mpr
    intro y hy
    change eval y (rename (Fin.castAdd 2) (aeval (liftedCoordinates P Q) F) - F) = 0
    rw [map_sub,eval_rename,substitute_eval,sub_eq_zero]
    exact congrArg (fun z ↦ eval z F) (section_front _ _ _ hy)
  · apply AlgHom.ext
    intro a
    obtain ⟨F,rfl⟩ := Ideal.Quotient.mk_surjective a
    apply Ideal.Quotient.eq.mpr
    intro x hx
    change eval x (aeval (liftedCoordinates P Q) (rename (Fin.castAdd 2) F) - F) = 0
    rw [map_sub,substitute_eval,eval_rename,sub_eq_zero]
    exact congrArg (fun z ↦ eval z F) (front_section _ _ x)

/-- The isomorphism carries both original classes to coordinate classes. -/
theorem coordinateRingEquiv_phase (j : Fin 2) :
    coordinateRingEquiv S P Q (Ideal.Quotient.mk (I) (![P,Q] j)) =
      Ideal.Quotient.mk (J) (X (j.natAdd n)) := by
  apply Ideal.Quotient.eq.mpr
  intro y hy
  change eval y (rename (Fin.castAdd 2) (![P,Q] j) - X (j.natAdd n)) = 0
  rw [map_sub,eval_rename,eval_X,sub_eq_zero]
  have coords := congrFun hy.2 j
  fin_cases j <;> exact coords.symm

local notation "π" => Spec.map (CommRingCat.ofHom (projectionPull S P Q).toRingHom)

def projectedPoint (y : zeroLocus K (J)) : zeroLocus K (I) :=
  ⟨front (n := 2) y.val,fun f hf ↦ by
    have zero := y.property (rename (Fin.castAdd 2) f) (fun t ht ↦ by
      change eval t (rename _ f) = 0
      rw [eval_rename]
      exact hf _ ht.1)
    change eval y.val (rename (Fin.castAdd 2) f) = 0 at zero
    rw [eval_rename] at zero
    exact zero⟩

theorem projectedPoint_spec (y : zeroLocus K (J)) :
    (π) (affinePoint (G) y) = affinePoint S (projectedPoint S P Q y) := by
  apply PrimeSpectrum.ext
  ext a
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
  change eval y.val (rename (Fin.castAdd 2) f) = 0 ↔ _
  rw [eval_rename]
  rfl

theorem projectedPoint_mem (y : zeroLocus K (J)) : y.val ∈ G ↔ front (n := 2) y.val ∈ S := by
  refine ⟨fun h ↦ h.1,fun hx ↦ ⟨hx,?_⟩⟩
  funext j
  have eq := congrArg (evaluation (G) y) (coordinateRingEquiv_phase S P Q j)
  change eval y.val (rename (Fin.castAdd 2) (![P,Q] j)) = eval y.val (X (j.natAdd n)) at eq
  rw [eval_rename,eval_X] at eq
  fin_cases j <;> exact eq.symm

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The isomorphism of closures identifies the actual constructible domains
at every prime, including nonclosed points. -/
theorem coordinateRingEquiv_domain [IsAlgClosed K] {a b : ℕ} (source : complexity S a) (target : complexity (G) b) :
    fourierSchemeDomain (G) target = (π) ⁻¹' fourierSchemeDomain S source := by
  have pre := (π).isConstructible_preimage (fourierSchemeDomain_constructible S source)
  have points (y : zeroLocus K (J)) : affinePoint (G) y ∈ fourierSchemeDomain (G) target ↔
      affinePoint (G) y ∈ (π) ⁻¹' fourierSchemeDomain S source := by
    change affinePoint (G) y ∈ fourierSchemeDomain (G) target ↔ (π) (affinePoint (G) y) ∈ fourierSchemeDomain S source
    rw [projectedPoint_spec,affinePoint_mem_fourierSchemeDomain,affinePoint_mem_fourierSchemeDomain]
    exact projectedPoint_mem S P Q y
  exact Set.Subset.antisymm
    (fourierSchemeDomain_subset_of_closedPoints (G) (fourierSchemeDomain_constructible _ target) pre fun y ↦ (points y).mp)
    (fourierSchemeDomain_subset_of_closedPoints (G) pre (fourierSchemeDomain_constructible _ target) fun y ↦ (points y).mpr)

end DimensionGrowth.BettiPhaseGraph
