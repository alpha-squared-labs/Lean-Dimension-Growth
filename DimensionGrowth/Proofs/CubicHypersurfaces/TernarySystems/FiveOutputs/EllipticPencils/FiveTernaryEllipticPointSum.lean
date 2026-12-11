/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryTwistedTateRamification

/-! The point side of the trace formula on the specified open scheme.
Over every finite extension the sum over scheme-valued points is the
original elliptic sum with the residue-field trace of the parameter. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial
open scoped Classical
namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier

variable {k : Type} [Field k] (m d e : k) (F : Type) [Field F] [Algebra k F]

local notation "A" => Ring m d e
local notation "W" => fun t : F ↦ QuarticDoubleCover.curve (fixedSquareDoubleCover
  (algebraMap k F m) (algebraMap k F d) (algebraMap k F e) t)

abbrev fieldPoints := {x : Spec (.of F) ⟶ Spec (.of A) //
  x ≫ Spec.algebraMap k A = Spec.algebraMap k F}

theorem parameterEvaluation (f : A →ₐ[k] F) :
    f.toRingHom.comp (algebraMap k[X] A) = eval₂RingHom (algebraMap k F) (f (parameter m d e)) := by
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
    exact f.commutes a
  · simp [parameter]

/-- The open has exactly one point over each smooth value of the parameter,
over the given field. Uniqueness uses the localization itself. -/
def fieldPointEquiv : fieldPoints m d e F ≃ {t : F // (W t).IsElliptic} :=
  Spec.homEquivAlgHom.trans {
    toFun := fun f ↦ ⟨f (parameter m d e), (factors_iff m d e _ _).mp ⟨f.toRingHom, parameterEvaluation m d e F f⟩⟩
    invFun := fun t ↦ by
      let h := (factors_iff m d e (algebraMap k F) t.val).mpr t.property
      refine { toRingHom := h.choose, commutes' := ?_ }
      intro a
      change h.choose (algebraMap k A a) = algebraMap k F a
      calc
        _ = (h.choose.comp (algebraMap k[X] A)) (C a) := rfl
        _ = _ := (DFunLike.congr_fun h.choose_spec (C a)).trans (eval₂_C ..)
    left_inv := by
      intro f
      apply AlgHom.toRingHom_injective
      apply IsLocalization.ringHom_ext (Submonoid.powers (fixedSquareDiscriminant m d e))
      exact (((factors_iff m d e _ _).mpr ((factors_iff m d e _ _).mp
        ⟨f.toRingHom, parameterEvaluation m d e F f⟩)).choose_spec).trans (parameterEvaluation m d e F f).symm
    right_inv := fun t ↦ Subtype.ext (characterCover_parameter m d e t.val _ ((factors_iff m d e _ t.val).mpr t.property).choose_spec) }

instance [Finite F] : Finite (fieldPoints m d e F) := Finite.of_injective _ (fieldPointEquiv m d e F).injective

variable [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [Fintype F]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)

/-- The actual geometric Frobenius operator over a field-valued scheme point. -/
abbrev fieldPointFrobenius (x : fieldPoints m d e F) :=
  let f : A →ₐ[k] F := Spec.homEquivAlgHom x
  twistedFibreRepresentation (Ω := AlgebraicClosure F) m d e ι ψ (f (parameter m d e)) f.toRingHom
    (parameterEvaluation m d e F f) (arithmeticFrobenius F (AlgebraicClosure F))⁻¹

/-- The local side of the trace formula, including every rational point of
the open exactly once. This also applies when the base finite field is not prime. -/
theorem fieldPoint_traceSum (odd : ringChar F ≠ 2) :
    letI := Fintype.ofFinite (fieldPoints m d e F)
    (∑ x : fieldPoints m d e F, ι (LinearMap.trace Coeff _ (fieldPointFrobenius m d e F ι ψ x))) =
      ∑ t : F with (W t).IsElliptic, ψ (Algebra.trace k F t) * ((W t).frobeniusTrace : ℂ) := by
  let := Fintype.ofFinite (fieldPoints m d e F)
  let s (t : F) := ψ (Algebra.trace k F t) * ((W t).frobeniusTrace : ℂ)
  calc
    _ = ∑ t : {t : F // (W t).IsElliptic}, s t := by
      apply Fintype.sum_equiv (fieldPointEquiv m d e F)
      intro x
      let f : A →ₐ[k] F := Spec.homEquivAlgHom x
      change ι (LinearMap.trace Coeff _ (fieldPointFrobenius m d e F ι ψ x)) = s (f (parameter m d e))
      exact (twistedFibre_closedTraceAndWeight (Ω := AlgebraicClosure F) m d e ι ψ
        (f (parameter m d e)) f.toRingHom (parameterEvaluation m d e F f) odd).1
    _ = _ := (Finset.sum_subtype _ (fun t ↦ by simp) s).symm

end DimensionGrowth.FixedSquareEllipticOpen
