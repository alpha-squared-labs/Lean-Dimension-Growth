/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneCurveTopWeight
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! The identity in the endomorphisms of a positive-rank lisse system
survives passage to geometric coinvariants over a characteristic-zero
coefficient field. Arithmetic Frobenius fixes its class. -/
public noncomputable section
open Module Representation
namespace DimensionGrowth
set_option autoImplicit false

variable {E G V : Type*} [Field E] [CharZero E] [Group G]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Nontrivial V]
  (ρ : Representation E G V) (H : Subgroup G) [H.Normal]

omit [CharZero E] [Nontrivial V] [FiniteDimensional E V] in
private theorem trace_conjugation (g : G) (u : Module.End E V) :
    LinearMap.trace E V ((ρ.linHom ρ) g u) = LinearMap.trace E V u := by
  change LinearMap.trace E V (ρ g * (u * ρ g⁻¹)) = _
  rw [LinearMap.trace_mul_cycle', ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

omit [H.Normal] in
/-- The trace descends to geometric coinvariants and sends the identity
to the rank of the original system. -/
theorem endomorphismIdentity_coinvariants_ne_zero :
    Coinvariants.mk ((ρ.linHom ρ).comp H.subtype) (LinearMap.id : Module.End E V) ≠ 0 := by
  let tr := Coinvariants.lift ((ρ.linHom ρ).comp H.subtype) (LinearMap.trace E V)
    (fun g ↦ LinearMap.ext (trace_conjugation ρ g.val))
  intro eq
  have zero : LinearMap.trace E V LinearMap.id = 0 := (congrArg tr eq).trans (map_zero tr)
  rw [LinearMap.trace_id] at zero
  exact (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := E) (M := V)).ne') zero

/-- If a top compact group is identified equivariantly with the geometric
endomorphism coinvariants with Tate twist `(-a)`, then its Frobenius has
the eigenvalue `q^a`, over the original coefficient field. -/
theorem topEndomorphism_tateEigenvalue (φ : G) {T : Type*} [AddCommGroup T] [Module E T]
    (e : T ≃ₗ[E] Coinvariants ((ρ.linHom ρ).comp H.subtype)) (F : Module.End E T)
    (q a : ℕ) (eq : ∀ t, e (F t) = (q:E)^a • (ρ.linHom ρ).toCoinvariants H φ (e t)) :
    F.HasEigenvalue ((q:E)^a) := by
  let u := Coinvariants.mk ((ρ.linHom ρ).comp H.subtype) (LinearMap.id : Module.End E V)
  have fixed : (ρ.linHom ρ).toCoinvariants H φ u = u := by
    apply congrArg (Coinvariants.mk ((ρ.linHom ρ).comp H.subtype))
    change ρ φ * (1 * ρ φ⁻¹) = 1
    rw [one_mul,← map_mul,mul_inv_cancel,map_one]
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := e.symm u)
  refine Module.End.hasEigenvector_iff.mpr ⟨?_,?_⟩
  · apply Module.End.mem_eigenspace_iff.mpr
    apply e.injective
    rw [eq,map_smul,LinearEquiv.apply_symm_apply,fixed]
  · intro h
    exact endomorphismIdentity_coinvariants_ne_zero ρ H
      ((e.apply_symm_apply u).symm.trans ((congrArg e h).trans (map_zero e)))

end DimensionGrowth
