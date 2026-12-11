/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseNonzeroIncidence
import Mathlib.RingTheory.MvPolynomial.Basic

/-! The scalar incidence in the descended block uses the independent
quadrics multiplying the original coefficient coordinates, including
the two-variable residue case. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {m : ℕ}

/-- The first normal coordinate is y and the remaining m coordinates
are z. On eliminating the coefficients the output vector is y(y,z). -/
def planeBase_centreOutputs (C : Poly k m) (hom : C.IsHomogeneous 3) : NormalForms k (m+1) (m+1) where
  outputs i := X 0*X i
  quadratic i := (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)
  independent := by
    let L := LinearMap.mulLeft k (X (0:Fin (m+1)) : Poly k (m+1))
    have inj : Function.Injective L := fun _ _ h ↦ mul_left_cancel₀ (X_ne_zero _) h
    exact (linearIndependent_X (Fin (m+1)) k).map' L (LinearMap.ker_eq_bot.mpr inj)
  residual := linearPullback (LinearMap.funLeft k k Fin.succ) C
  cubic := homogeneous_linearPullback _ hom

theorem planeBase_centreOutputs_value (C : Poly k m) (hom : C.IsHomogeneous 3) (x : Vec k (m+1)) :
    (planeBase_centreOutputs C hom).mapValue x=x 0 • x := by
  funext i
  change eval x (X 0*X i)=x 0*x i
  simp

/-- The two essential branches use these actual quadrics in their spatial
variables. This yields the uniform incidence dimension and the twist
injection over the algebraic closure where top-degree support is measured. -/
theorem planeBase_blockCentreGeometry [IsAlgClosed k] (C : Poly k m) (hom : C.IsHomogeneous 3)
    (p v : Vec k (m+1)) :
    let M := planeBase_centreOutputs C hom
    dimAtMost (nonzeroCentreEndpointFiber M p v) 2 ∧
      Set.InjOn (fun z : Vec k ((m+1)+2) ↦ (back z 1 • M.mapValue (front z+p),front z))
        (nonzeroCentreEndpointFiber M p v) := by
  exact planeBase_nonzeroCentreGeometry (planeBase_centreOutputs C hom) (LinearMap.proj 0)
    (LinearEquiv.refl k _) (planeBase_centreOutputs_value C hom) p v

end DimensionGrowth
