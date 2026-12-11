/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurveMarkedDoubleGraph
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Divisors.EtaleCurvePrincipalTuples
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveMarkedPairEncoding

/-! The doubling relation for the full bounded reduced parameter set is
the finite union of its ordered degree strata. The actual coordinate
maps of the punctured proper curve realize each of these strata. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections
open CurveMarkedPredicates
set_option quotPrecheck false
variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C]
  [Algebra k C.functionField] {o : closedPoints C} (U : PuncturedAffineChart (k := k) o)
  (f : C ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 1 f]
  (dim : topologicalKrullDim C = 1)
  (scalars : algebraMap k C.functionField = EtaleField.functionFieldConstants f)
  {n : ℕ} (π : Poly k n →ₐ[k] U.coord) (onto : Function.Surjective π) (M : ℕ)
local notation "Y" => {x : closedPoints C // x ≠ o}
local notation "p" => ordinaryClosedPrincipalDivisor C dim
local notation "pt" => U.pointCoordinates π
local notation "E" => CurveOrderedDivisor.encode o M (pt)
local notation "T" => reducedDivisorParameters (p) o M
local notation "A" => CurveOrderedDivisor.readDivisor o M (pt)
local notation "S" => CurveOrderedDivisor.locus o M (pt) (T)
local notation "N" => (M+1)+M*n

/-- A pair of actual ordered tuples on the two prescribed degree strata. -/
def orderedDegreeDouble (a b : Fin (M+1)) (y : Fin a.val ⊕ Fin b.val → Y) : Prop :=
  let F := CurveOrderedDivisor.divisor o M ⟨a,y ∘ Sum.inl⟩
  let G := CurveOrderedDivisor.divisor o M ⟨b,y ∘ Sum.inr⟩
  F ∈ T ∧ G ∈ T ∧ ∃ (u : Additive C.functionFieldˣ) (t : ℤ),
    F - 2 • G = (p) u + t • WeilDivisor.ofPoint o

include onto in
private theorem boundedGraph_of_orderedDegreeCuts
    (pieces : ∀ a b : Fin (M+1), Cut (fun v : Vec k (N+N) ↦
      ∃ y : Fin a.val ⊕ Fin b.val → Y, orderedDegreeDouble (o := o) dim M a b y ∧
        (E) ⟨a,y ∘ Sum.inl⟩ = front v ∧ (E) ⟨b,y ∘ Sum.inr⟩ = back v)) :
    ∃ b, complexity {z : Vec k (N+N) | front z ∈ S ∧ back z ∈ S ∧
      ∃ (u : Additive C.functionFieldˣ) (t : ℤ),
        (A) (front z) - 2 • (A) (back z) = (p) u + t • WeilDivisor.ofPoint o} b := by
  apply (Cut.some fun a ↦ Cut.some (pieces a)).congr
  intro v
  have inj := U.pointCoordinates_injective π onto
  constructor
  · rintro ⟨a,b,y,⟨hF,hG,rel⟩,ea,eb⟩
    rw [← ea,← eb,CurveOrderedDivisor.read_encode o M (pt) inj,CurveOrderedDivisor.read_encode o M (pt) inj]
    exact ⟨⟨_,hF,rfl⟩,⟨_,hG,rfl⟩,rel⟩
  · rintro ⟨⟨⟨a,x⟩,hF,ea⟩,⟨⟨b,y⟩,hG,eb⟩,rel⟩
    rw [← ea,← eb,CurveOrderedDivisor.read_encode o M (pt) inj,CurveOrderedDivisor.read_encode o M (pt) inj] at rel
    exact ⟨a,b,Sum.elim x y,⟨hF,hG,rel⟩,ea,eb⟩

include f scalars onto in
/-- The actual doubling graph of reduced effective representatives is
constructible in the single affine coordinate space with degree tags. -/
theorem PuncturedAffineChart.orderedDoubleGraph_complexity :
    ∃ b, complexity {z : Vec k (N+N) | front z ∈ S ∧ back z ∈ S ∧
      ∃ (u : Additive C.functionFieldˣ) (t : ℤ),
        (A) (front z) - 2 • (A) (back z) = (p) u + t • WeilDivisor.ofPoint o} b := by
  have chart := U.coordinateRange_cut π onto
  have principal := U.principalTuples_test f dim scalars π onto
  apply boundedGraph_of_orderedDegreeCuts U dim π onto M
  intro a b
  exact encodedPair_cut o M (pt) chart a b (reducedMarkedDouble_test f dim o (pt)
    (U.pointCoordinates_injective π onto) chart principal M a b)

end DimensionGrowth.EtaleCompactSections
