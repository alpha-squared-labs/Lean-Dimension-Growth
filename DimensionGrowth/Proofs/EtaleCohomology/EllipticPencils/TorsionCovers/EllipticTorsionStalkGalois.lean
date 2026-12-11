/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticTorsionSheaf
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleStalkGalois

/-! Geometric point automorphisms on the étale torsion covers.
Coordinates identify their action with the group homomorphism on the
base change of the chosen Weierstrass fibre. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry WeierstrassCurve
open DimensionGrowth.EllipticQuadraticPointCount (curve)
open scoped Classical WeierstrassCurve
namespace DimensionGrowth.EllipticHalving

variable {Ω : Type} [Field Ω] [DecidableEq Ω]

/-- Transport only the equation used to type a point. In particular
both affine coordinates are preserved. -/
def pointCongr {V W : WeierstrassCurve Ω} (eq : V = W) : V.toAffine.Point ≃+ W.toAffine.Point :=
  eq ▸ AddEquiv.refl _

theorem pointCongr_some {V W : WeierstrassCurve Ω} (eq : V = W) {x y : Ω}
    (h : V.toAffine.Nonsingular x y) :
    pointCongr eq (Affine.Point.some x y h) = Affine.Point.some x y (eq ▸ h) := by
  subst W
  rfl

variable {R F : Type} [CommRing R] [Nontrivial R] [Field F] [Algebra F Ω]
  [IsSepClosed Ω] [NeZero (2:Ω)] (a b c i : R) (half : 2*i=1)
  (smooth : (curve a b c).IsElliptic) (f : R →+* F)

local notation "φ" => RingHom.comp (algebraMap F Ω) f
local notation "P" => primitiveSheaf a b c i half smooth
local notation "Φ" => AffineEtaleStalk.geometricPoint (Ω := Ω) f

/-- The site-theoretic action on each primitive stalk is the usual
action on the very same elliptic curve, for arbitrary geometric
smooth fibres as well as the geometric generic point. -/
theorem primitiveStalk_galois (W : WeierstrassCurve F)
    (model : curve (φ a) (φ b) (φ c) = W⁄Ω) (g : Ω ≃ₐ[F] Ω) (n : ℕ)
    (x : (Φ).sheafFiber.obj (P n)) :
    pointCongr model (primitiveStalk a b c i half smooth φ n
      ((AffineEtaleStalk.pointMap f g).sheafFiber.app (P n) x)).val =
      Affine.Point.map (W' := W) g.toAlgHom
        (pointCongr model (primitiveStalk a b c i half smooth φ n x).val) := by
  let L := tower a b c i half smooth n
  let E := AffineEtaleStalk.stalkOver R L.Carrier L.etale φ
  let y := (AffineEtaleStalk.pointMap f g).sheafFiber.app (P n) x
  have eq := AffineEtaleStalk.stalkOver_galois f g L.Carrier L.etale x
  change pointCongr model (Affine.Point.some ((E y).val L.x) ((E y).val L.y) _) =
    Affine.Point.map (W' := W) g.toAlgHom
      (pointCongr model (Affine.Point.some ((E x).val L.x) ((E x).val L.y) _))
  rw [pointCongr_some, pointCongr_some, Affine.Point.map_some, Affine.Point.some.injEq]
  exact ⟨DFunLike.congr_fun eq L.x, DFunLike.congr_fun eq L.y⟩

end DimensionGrowth.EllipticHalving
