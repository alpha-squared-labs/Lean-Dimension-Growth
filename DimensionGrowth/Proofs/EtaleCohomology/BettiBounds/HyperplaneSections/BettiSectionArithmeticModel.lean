/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionArithmeticModelRank

/-! Arithmetic hyperplane ranks from one finite closed parameter. Both
the cut phase and its degree bound use the actual coordinate substitution.
The finite ambient coefficient sheaf is the one used at specialization. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph
open BettiIncidenceBaseChange EllipticArtinSchreier WeilDeformation
attribute [local instance] HasDerivedCategory.standard sectionRestrictionPush sectionRestrictionSheaf
  sectionRestrictionMarkedFiniteType sectionRestrictionPolyFiniteType
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 50000
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
  {d D : ℕ} (s : FinitePhaseSection k D (d+1)) (j : Fin (d+1)) (e : Fin (d+1) ≃ Option (Fin d))
local notation "Ω" => AlgebraicClosure s.field
local notation "a" => finSuccAboveEquiv j
local notation "spec" g:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom g))
local notation "A" T:arg z:arg => signedCoordinateRing T z
local notation "π" T:arg z:arg => Spec.algebraMap T (A T z)
local notation "pt" T:arg z:arg => GeometricPoint (Spec (.of (A T z)))
local notation "geom" u:arg => fun z ↦ (u z : Ω)
local notation "iA" u:arg => spec (sectionAffineMap j (a) e (geom u))
local notation "iS" u:arg v:arg w:arg mark:arg => spec (markedSectionMap j (a) e (geom u) v w mark)
local notation "pA" => Spec.algebraMap (Ω) (Poly (Ω) (d+1))

/-- A finite parameter whose geometric cut gives all needed surjections
for the original additive coefficient. -/
@[expose] def AdditiveClosedSection : Prop :=
  ∃ M : IntermediateField s.field (Ω), FiniteDimensional s.field M ∧ ∃ u : Fin (d+1) → M,
    ∃ (J : CompactificationOf (Over.mk (pA))) (JZ : CompactificationOf (Over.mk ((iA u) ≫ (pA)))),
      SectionModelSurjections (iA u) (pA) J JZ d (additiveModelLevel ι ψ s.field (Ω) s.phase)

/-- The same finite-parameter condition on the genuine marked opens. -/
@[expose] def MarkedClosedSection (v : Fin (d+1)) (w : Fin d) (mark : e v = some w)
    (x : pt s.field v) (odd : ringChar k ≠ 2) : Prop :=
  ∃ M : IntermediateField s.field (Ω), FiniteDimensional s.field M ∧ ∃ u : Fin (d+1) → M,
    ∃ (J : CompactificationOf (Over.mk (π (Ω) v))) (JZ : CompactificationOf (Over.mk ((iS u v w mark) ≫ (π (Ω) v)))),
      SectionModelSurjections (iS u v w mark) (π (Ω) v) J JZ d
        (signedModelLevel ι ψ s.field (Ω) v s.phase x ((Algebra.ringChar_eq k s.field) ▸ odd))

omit [Fintype k] in
private theorem cutDegree (M : IntermediateField s.field (Ω)) (u : Fin (d+1) → M) :
    (sectionAffineMap j (a) e u (MvPolynomial.map (algebraMap s.field M) s.phase)).totalDegree ≤ D := by
  apply (sectionAffineMap_degree j (a) e u _).trans
  simpa only [totalDegree,support_map_of_injective _ (algebraMap s.field M).injective] using s.degree

omit [Fintype k] in
private theorem closureTower (M : IntermediateField s.field (Ω)) : IsScalarTower k M (Ω) := by
  apply IsScalarTower.of_algebraMap_eq
  intro r
  rfl

/-- A closed geometric additive cut produces the concrete finite phase
section of controlled degree, simultaneously for all compared ranks. -/
theorem exists_additiveArithmeticSection (odd : ringChar k ≠ 2) (char : s.character = .additive)
    (good : AdditiveClosedSection ι ψ s j e) :
    ∃ t : FinitePhaseSection k D d, ∀ r ≤ d, s.complementRank ι ψ odd (d+1) r ≤ t.complementRank ι ψ odd d r := by
  classical
  obtain ⟨M,fd,u,J,JZ,h⟩ := good
  have : Finite M := Module.finite_of_finite s.field
  let : Fintype M := Fintype.ofFinite M
  have : IsAlgClosure M (Ω) := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K:=s.field) M⟩
  have : IsScalarTower k M (Ω) := closureTower s M
  let Q := sectionAffineMap j (a) e u (map (algebraMap s.field M) s.phase)
  let t : FinitePhaseSection k D d := { field := M, phase := Q, degree := cutDegree s j e M u, character := .additive }
  refine ⟨t,fun r le ↦ ?_⟩
  unfold FinitePhaseSection.complementRank FinitePhaseSection.compactRank
  rw [char]
  exact additiveModel_complementRanks ι ψ s.field M (Ω) j (a) e u s.phase odd J JZ h r le

/-- A closed cut of the marked chart gives a section with the surviving
invertible variable, over the same finite extension as its coefficients. -/
theorem exists_markedArithmeticSection (odd : ringChar k ≠ 2) (v : Fin (d+1)) (w : Fin d) (mark : e v = some w)
    (x : pt s.field v) (c : CompactificationOf (Over.mk (π s.field v))) (char : s.character = .signed v x c)
    (good : MarkedClosedSection ι ψ s j e v w mark x odd) :
    ∃ t : FinitePhaseSection k D d, ∀ r ≤ d, s.complementRank ι ψ odd (d+1) r ≤ t.complementRank ι ψ odd d r := by
  classical
  obtain ⟨M,fd,u,J,JZ,h⟩ := good
  have : Finite M := Module.finite_of_finite s.field
  let : Fintype M := Fintype.ofFinite M
  have : IsAlgClosure M (Ω) := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K:=s.field) M⟩
  have : IsScalarTower k M (Ω) := closureTower s M
  let point {m : ℕ} (z : Fin m) := parameterBasepoint M ((signedCoordinatePoints (M:=M) z M) ⟨fun _ ↦ 1,one_ne_zero⟩).toRingHom
  let comp {m : ℕ} (z : Fin m) : CompactificationOf (Over.mk (π M z)) := IsCofiltered.nonempty.some
  let Q := sectionAffineMap j (a) e u (map (algebraMap s.field M) s.phase)
  let t : FinitePhaseSection k D d :=
    { field := M, phase := Q, degree := cutDegree s j e M u, character := .signed w (point w) (comp w) }
  refine ⟨t,fun r le ↦ ?_⟩
  unfold FinitePhaseSection.complementRank FinitePhaseSection.compactRank
  rw [char]
  exact markedModel_complementRanks ι ψ s.field M (Ω) j (a) e u s.phase v w mark odd
    x (point v) (point w) c (comp v) (comp w) J JZ h r le

/-- Only the closed-parameter geometric inputs remain in the two chart
types. The pivot and surviving marked coordinate are selected before
specializing. -/
theorem arithmeticHyperplaneRanks_of_closedSections (odd : ringChar k ≠ 2) (D : ℕ)
    (add : ∀ (d : ℕ), 0 < d → ∀ s : FinitePhaseSection k D (d+1), s.character = .additive →
      AdditiveClosedSection ι ψ s 0 (finSuccEquiv d))
    (signed : ∀ (d : ℕ) (hd : 0 < d) (s : FinitePhaseSection k D (d+1)) (v : Fin (d+1)) (x c),
      s.character = .signed v x c → let w : Fin d := ⟨0,hd⟩
        let e := (Equiv.swap v w.succ).trans (finSuccEquiv d)
        MarkedClosedSection ι ψ s 0 e v w (by simp [e]) x odd) :
    ArithmeticHyperplaneRanks ι ψ odd D := by
  intro d hd s
  cases hc : s.character with
  | additive => exact exists_additiveArithmeticSection ι ψ s 0 _ odd hc (add d hd s hc)
  | signed v x c =>
    let w : Fin d := ⟨0,hd⟩
    let e := (Equiv.swap v w.succ).trans (finSuccEquiv d)
    exact exists_markedArithmeticSection ι ψ s 0 e odd v w (by simp [e]) x c hc (signed d hd s v x c hc)

end DimensionGrowth.BettiPhaseGraph
