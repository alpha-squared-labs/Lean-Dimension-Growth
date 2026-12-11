/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernaryEllipticTorsion
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticTorsionStalkLimit

/-! The full torsion system of the original pencil and the action on
its compatible geometric stalks at both closed and generic points. -/

@[expose] public noncomputable section
open Polynomial WeierstrassCurve CategoryTheory AlgebraicGeometry
open DimensionGrowth.EllipticQuadraticPointCount (curve)
open scoped Classical WeierstrassCurve
namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier

variable {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "W" => equation m d e

/-- This layer includes the identity and every smaller exact order. -/
abbrev fullTorsionSheaf := EllipticHalving.fullSheaf (W).a₂ (W).a₄ (W).a₆
  (halfScalar m d e) (halfScalar_spec m d e) (normalizedElliptic m d e)

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [DecidableEq Ω] [IsSepClosed Ω] [NeZero (2:Ω)]
  (ι : k →+* F) (t : F) (f : Ring m d e →+* F)
  (over : f.comp (algebraMap k[X] (Ring m d e)) = eval₂RingHom ι t)

local notation "V" => QuarticDoubleCover.curve (fixedSquareDoubleCover (ι m) (ι d) (ι e) t)
local notation "φ" => RingHom.comp (algebraMap F Ω) f

include over in
theorem geometricFibre_model : curve (φ (W).a₂) (φ (W).a₄) (φ (W).a₆) = V⁄Ω := by
  have h : curve (f (W).a₂) (f (W).a₄) (f (W).a₆) = V := by
    rw [← EllipticHalving.map_curve, ← normalized m d e]
    exact fibre m d e ι t f over
  exact (EllipticHalving.map_curve (algebraMap F Ω) _ _ _).symm.trans
    (congrArg (fun E : WeierstrassCurve F ↦ E⁄Ω) h)

abbrev compatibleTorsionStalks := EllipticHalving.CompatibleStalks (Ω := Ω)
  (W).a₂ (W).a₄ (W).a₆ (halfScalar m d e) (halfScalar_spec m d e) (normalizedElliptic m d e) f

/-- The inverse limit of the geometric stalks of the entire pencil
tower, with its canonical map to the integral Tate module. -/
def fibreTate : compatibleTorsionStalks (Ω := Ω) m d e f ≃ twoAdicTate (V⁄Ω).toAffine.Point :=
  EllipticHalving.tateStalk _ _ _ _ (halfScalar_spec m d e) (normalizedElliptic m d e) f V
    (geometricFibre_model m d e ι t f over)

/-- This comparison intertwines the Galois action coming from the actual
étale site with the coordinatewise representation used throughout the pencil. -/
theorem fibreTate_galois (g : Ω ≃ₐ[F] Ω) (s : compatibleTorsionStalks (Ω := Ω) m d e f) :
    fibreTate m d e ι t f over
      (EllipticHalving.stalkGalois _ _ _ _ (halfScalar_spec m d e) (normalizedElliptic m d e) f g s) =
      pointTateAction V g (fibreTate m d e ι t f over s) :=
  EllipticHalving.tateStalk_galois _ _ _ _ (halfScalar_spec m d e) (normalizedElliptic m d e) f V
    (geometricFibre_model m d e ι t f over) g s

local notation "ιg" => RingHom.comp (RatFunc.C (K := Alg k)) (algebraMap k (Alg k))

/-- The geometric generic curve is the fibre of the same localized equation
at the generic parameter over the algebraic closure of the constants. -/
def genericEvaluation : Ring m d e →+* RatFunc (Alg k) :=
  ((factors_iff m d e ιg RatFunc.X).mpr (geometricGeneric_elliptic m d e)).choose

theorem genericEvaluation_over : (genericEvaluation m d e).comp (algebraMap k[X] (Ring m d e)) =
    eval₂RingHom ιg RatFunc.X :=
  ((factors_iff m d e ιg RatFunc.X).mpr (geometricGeneric_elliptic m d e)).choose_spec

instance genericTwoNeZero : NeZero (2 : GenericPoint (Alg k)) :=
  let j := (algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k))).comp ιg
  ⟨fun h ↦ NeZero.ne (2:k) (j.injective (by simpa only [map_ofNat, map_zero] using h))⟩

def genericTate : compatibleTorsionStalks (Ω := GenericPoint (Alg k)) m d e (genericEvaluation m d e) ≃
    curveTate (fixedSquareGenericCurve m d e) :=
  fibreTate m d e ιg RatFunc.X (genericEvaluation m d e) (genericEvaluation_over m d e)

theorem genericTate_galois (g : GeometricGroup (Alg k))
    (s : compatibleTorsionStalks (Ω := GenericPoint (Alg k)) m d e (genericEvaluation m d e)) :
    genericTate m d e (EllipticHalving.stalkGalois _ _ _ _ (halfScalar_spec m d e) (normalizedElliptic m d e)
      (genericEvaluation m d e) g s) = curveTateAction (fixedSquareGenericCurve m d e) g (genericTate m d e s) :=
  fibreTate_galois m d e ιg RatFunc.X (genericEvaluation m d e) (genericEvaluation_over m d e) g s

end DimensionGrowth.FixedSquareEllipticOpen
