/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityRelativeEndpointPhase
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Funext

/-! Polynomial coordinates of the original geometric scalar frame. The
full polynomial algebra is free over the normal and scalar parameters. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Endpoint
variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t)
local notation "Ω" => Alg k

/-- Combine the geometric endpoint frame with the original two scalars. -/
def scalarFrameEquiv : Vec Ω (f+(t+2)) ≃ₗ[Ω] Vec Ω (2+n) :=
  (splitEndpointCoordinates Ω f (t+2)).trans
    (((LinearEquiv.refl Ω (Vec Ω f)).prodCongr (splitEndpointCoordinates Ω t 2)).trans
      ((LinearEquiv.prodAssoc Ω (Vec Ω f) (Vec Ω t) (Vec Ω 2)).symm.trans
        ((E.frame.symm.prodCongr (LinearEquiv.refl Ω (Vec Ω 2))).trans
          ((LinearEquiv.prodComm Ω (Vec Ω n) (Vec Ω 2)).trans (splitEndpointCoordinates Ω 2 n).symm))))

theorem scalarFrameEquiv_append (a : Vec Ω f) (z : Vec Ω (t+2)) :
    E.scalarFrameEquiv (Fin.append a z) = E.scalarLift a z := by
  change E.scalarLift (front (Fin.append a z)) (back (Fin.append a z)) = _
  have ha : front (Fin.append a z) = a := funext fun _ ↦ Fin.append_left ..
  have hz : back (Fin.append a z) = z := funext fun _ ↦ Fin.append_right ..
  rw [ha,hz]

private def framePullback {K : Type} [Field K] [Infinite K] {u v : ℕ}
    (L : Vec K u ≃ₗ[K] Vec K v) : Poly K v ≃+* Poly K u :=
  (AlgEquiv.ofAlgHom (linearPullback L.toLinearMap) (linearPullback L.symm.toLinearMap)
    (AlgHom.ext fun P ↦ MvPolynomial.funext fun x ↦ by
      change eval x (linearPullback L.toLinearMap (linearPullback L.symm.toLinearMap P)) = eval x P
      simp only [eval_linearPullback,LinearEquiv.coe_toLinearMap,L.symm_apply_apply])
    (AlgHom.ext fun P ↦ MvPolynomial.funext fun x ↦ by
      change eval x (linearPullback L.symm.toLinearMap (linearPullback L.toLinearMap P)) = eval x P
      simp only [eval_linearPullback,LinearEquiv.coe_toLinearMap,L.apply_symm_apply])).toRingEquiv

private def freeSplit {K : Type} [Field K] (f m : ℕ) : Poly K (f+m) ≃+* Poly (Poly K m) f :=
  (MvPolynomial.renameEquiv K (finSumFinEquiv (m := f) (n := m)).symm).toRingEquiv.trans
    (MvPolynomial.sumRingEquiv K (Fin f) (Fin m))

private theorem freeSplit_eval {K : Type} [Field K] {f m : ℕ} (a : Vec K f) (z : Vec K m) (P : Poly K (f+m)) :
    eval₂ (eval z) a (freeSplit f m P) = eval (Fin.append a z) P := by
  apply DFunLike.congr_fun (f := (eval₂Hom (eval z) a).comp (freeSplit f m).toRingHom) (g := eval (Fin.append a z)) _ P
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [freeSplit]
  · intro i
    cases i using Fin.addCases with
    | left j => simp [freeSplit]
    | right j => simp [freeSplit]

/-- The geometric change of variables gives an isomorphism of the actual
polynomial rings, over the algebraic closure of the given finite field. -/
@[no_expose] def scalarFramePolynomialEquiv : Poly Ω (2+n) ≃+* Poly (Poly Ω (t+2)) f :=
  (framePullback E.scalarFrameEquiv).trans (freeSplit f (t+2))

theorem scalarFramePolynomial_eval (P : Poly Ω (2+n)) (a : Vec Ω f) (z : Vec Ω (t+2)) :
    eval₂ (eval z) a (E.scalarFramePolynomialEquiv P) = eval (E.scalarLift a z) P := by
  change eval₂ _ _ (freeSplit f (t+2) (linearPullback E.scalarFrameEquiv.toLinearMap P)) = _
  rw [freeSplit_eval,eval_linearPullback]
  exact congrArg (fun x ↦ eval x P) (E.scalarFrameEquiv_append a z)

theorem scalarFramePolynomial_phase (h l : Vec k n) :
    E.scalarFramePolynomialEquiv (geometric (E.originalScalarPolynomial h l)) = E.freeVariablePolynomial h l := by
  apply MvPolynomial.ext
  intro u
  apply MvPolynomial.funext
  intro z
  have hP : MvPolynomial.map (eval z) (E.scalarFramePolynomialEquiv (geometric (E.originalScalarPolynomial h l))) =
      MvPolynomial.map (eval z) (E.freeVariablePolynomial h l) := MvPolynomial.funext fun a ↦ by
    rw [eval_map,eval_map,E.scalarFramePolynomial_eval,E.freeVariablePolynomial_eval h l true]
    rfl
  simpa only [coeff_map] using congrArg (fun Q : Poly Ω f ↦ Q.coeff u) hP

end DimensionGrowth.Endpoint
