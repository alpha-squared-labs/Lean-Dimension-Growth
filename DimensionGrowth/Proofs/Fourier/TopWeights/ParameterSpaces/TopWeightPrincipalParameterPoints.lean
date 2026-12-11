/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightStratification
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePrincipalPoints
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FieldValuedPointCount

/-! Original parameter coordinates as field-valued points on an arithmetic
principal open of a closed affine chart, over any field of definition. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth
open Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k K : Type} [Field k] [Field K] [Algebra K (Alg k)] {p : ℕ}
    (I : Ideal (Poly K p)) (g : Poly K p)
local notation "R" => Localization.Away (Ideal.Quotient.mk I g)

/-- Equations and the principal inequation evaluated on the actual
parameter coordinates in the fixed algebraic closure. -/
def principalParameterLocus : Set (Vec (Alg k) p) :=
  {z | (∀ f ∈ I, aeval z f = 0) ∧ aeval z g ≠ 0}

variable (E : TopWeightExtension k) [Algebra K E.carrier]
    (overK : ∀ a : K, E.embedding (algebraMap K E.carrier a) = algebraMap K (Alg k) a)
local notation "S" => principalParameterLocus (k:=k) I g

include overK in
/-- Evaluation of the equations and the inequation descends through
the chosen embedding of the field of parameters. -/
theorem principalParameterEquations (z : Vec E.carrier p) :
    z ∈ E.points (S) ↔ (∀ f ∈ I, aeval z f = 0) ∧ aeval z g ≠ 0 := by
  let j : E.carrier →ₐ[K] Alg k := { toRingHom := E.embedding.toRingHom, commutes' := overK }
  have evalEq (f : Poly K p) : aeval (extendVec E.embedding.toRingHom z) f = j (aeval z f) :=
    (MvPolynomial.comp_aeval_apply z j f).symm
  rw [E.mem_points]
  change ((∀ f ∈ I, aeval (extendVec E.embedding.toRingHom z) f = 0) ∧ _) ↔ _
  have zero (x : E.carrier) : j x = 0 ↔ x = 0 := j.injective.eq_iff' (map_zero j)
  simp only [evalEq,ne_eq,zero]

include overK in
/-- For every compatible finite extension, rational parameters on the
original chart are exactly the field-valued points of its localization. -/
def principalParameterFieldPoints : ↥(E.points (S)) ≃ fieldValuedPoints (Spec.algebraMap K (R)) E.carrier :=
  (Equiv.subtypeEquivRight (principalParameterEquations I g E overK)).trans
    ((principalPolynomialPointsEquiv (L:=E.carrier) I g).symm.trans Spec.homEquivAlgHom.symm)

/-- The scheme point assigned by this equivalence evaluates every
polynomial at the original parameter, including its ambient coordinates. -/
theorem principalParameterFieldPoints_eval (v : E.points (S)) (f : Poly K p) :
    Spec.homEquivAlgHom (principalParameterFieldPoints I g E overK v) (principalPolynomialClass I g f) =
      aeval v.val f := by
  let e := principalPolynomialPointsEquiv (L:=E.carrier) I g
  let z := (Equiv.subtypeEquivRight (principalParameterEquations I g E overK)) v
  change Spec.homEquivAlgHom (Spec.homEquivAlgHom.symm (e.symm z)) _ = _
  rw [Equiv.apply_symm_apply,principalPolynomialPointsEquiv_eval]
  change aeval (e (e.symm z)).val f = _
  rw [Equiv.apply_symm_apply]
  rfl

end DimensionGrowth
