/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticTorsionTowerPoints
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleStalk

/-! The actual primitive two-power covers on the small étale site.
Their geometric stalks are the primitive torsion points of the
specialized curve; the transition morphism on stalks is doubling. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
open DimensionGrowth.EllipticQuadraticPointCount (curve)
open scoped Classical
namespace DimensionGrowth.EllipticHalving

variable {R : Type} [CommRing R] [Nontrivial R] (a b c i : R) (half : 2*i=1)
    (smooth : (curve a b c).IsElliptic)

local notation "T" => tower a b c i half smooth

def primitiveSheaf (n : ℕ) : Sheaf (Scheme.smallEtaleTopology (Spec (.of R))) Type :=
  AffineEtaleStalk.sheaf R (T n).Carrier (T n).etale

def transitionAlgebra (n : ℕ) : (T n).Carrier →ₐ[R] (T (n+1)).Carrier :=
  AdjoinRoot.ofAlgHom R (slopePolynomial (T n))

def transitionSheaf (n : ℕ) : primitiveSheaf a b c i half smooth (n+1) ⟶ primitiveSheaf a b c i half smooth n :=
  AffineEtaleStalk.sheafMap (T n).etale (T (n+1)).etale (transitionAlgebra a b c i half smooth n)

variable {Ω : Type} [Field Ω] [DecidableEq Ω] [IsSepClosed Ω] [NeZero (2:Ω)] (φ : R →+* Ω)

local notation "Φ" => Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom φ))

def primitiveStalk (n : ℕ) : (Φ).sheafFiber.obj (primitiveSheaf a b c i half smooth n) ≃
    {Q : (curve (φ a) (φ b) (φ c)).toAffine.Point // (2^(n+1):ℕ) • Q=0 ∧ (2^n:ℕ) • Q≠0} :=
  (AffineEtaleStalk.stalkOver R (T n).Carrier (T n).etale φ).trans (towerPointsEquiv smooth φ i half n)

theorem primitiveStalk_transition (n : ℕ) (x : (Φ).sheafFiber.obj (primitiveSheaf a b c i half smooth (n+1))) :
    (primitiveStalk a b c i half smooth φ n ((Φ).sheafFiber.map (transitionSheaf a b c i half smooth n) x)).val =
      (2:ℕ) • (primitiveStalk a b c i half smooth φ (n+1) x).val := by
  let g := AffineEtaleStalk.stalkOver R (T (n+1)).Carrier (T (n+1)).etale φ x
  let prev := previous smooth φ i half (T n) g
  have eq : AffineEtaleStalk.stalkOver R (T n).Carrier (T n).etale φ
      ((Φ).sheafFiber.map (transitionSheaf a b c i half smooth n) x) = prev := Subtype.ext
    (AffineEtaleStalk.stalkOver_map (T n).etale φ (T (n+1)).etale (transitionAlgebra a b c i half smooth n) x)
  change (T n).point smooth φ ((AffineEtaleStalk.stalkOver R (T n).Carrier (T n).etale φ)
    ((Φ).sheafFiber.map (transitionSheaf a b c i half smooth n) x)) = (2:ℕ) • (T (n+1)).point smooth φ g
  rw [eq]
  exact (previous_doubles smooth φ i half (T n) g).symm

end DimensionGrowth.EllipticHalving
