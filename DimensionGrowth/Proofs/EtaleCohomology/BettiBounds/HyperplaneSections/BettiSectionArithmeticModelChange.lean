/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionArithmeticModelLevels

/-! Finite scalar extension preserves the original coefficient sheaf in
each residue level on the concrete polynomial and marked geometric charts. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier WeilDeformation
attribute [local instance] HasDerivedCategory.standard sectionRestrictionPush sectionRestrictionSheaf
  restrictionPolyIntegrallyClosed sectionRestrictionPolyNoeth restrictionMarkedIntegrallyClosed sectionRestrictionMarkedNoeth
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
  (L M Ω : Type) [Field L] [Fintype L] [Algebra k L] [Field M] [Fintype M] [Algebra k M]
  [Field Ω] [Algebra k Ω] [Algebra L Ω] [Algebra M Ω] [IsScalarTower k L Ω] [IsScalarTower k M Ω]
  {m : ℕ} (P : Poly L m) (Q : Poly M m) (eqn : map (algebraMap L Ω) P = map (algebraMap M Ω) Q)
local notation "B" => parameterSite
local notation "x₀" F:arg => parameterBasepoint F (MvPolynomial.eval (fun _ : Fin m ↦ (0:F)))
local notation "poly" F:arg => MvPolynomial.mapAlgHom (σ:=Fin m) (Algebra.ofId F Ω)
local notation "A" F:arg v:arg => signedCoordinateRing F v
local notation "loc" F:arg v:arg => algebraMap (Poly F m) (A F v)

include eqn in
def additiveModelLevel_change (odd : ringChar k ≠ 2) (n : ℕ) :
    additiveModelLevel ι ψ L Ω P n ≅ additiveModelLevel ι ψ M Ω Q n := by
  have : IsNormal (Spec (.of (Poly L m))) := isNormal_spec_of_isIntegrallyClosed _
  have : IsNormal (Spec (.of (Poly M m))) := isNormal_spec_of_isIntegrallyClosed _
  exact geometryResidue_changeField (adj:=sectionRestrictionPush) (shV:=sectionRestrictionSheaf) (shT:=inferInstance)
    (B) ι ψ (poly L) (poly M) P Q (map (algebraMap M Ω) Q) eqn rfl (x₀ L) (x₀ M)
    (schemeSizeBelow_spec_mvPolynomial L (B) (Fin m)) (schemeSizeBelow_spec_mvPolynomial M (B) (Fin m)) odd n

variable (v : Fin m) (xL : GeometricPoint (Spec (.of (A L v)))) (xM : GeometricPoint (Spec (.of (A M v))))

include eqn in
def signedModelLevel_change (odd : ringChar k ≠ 2) (n : ℕ) :
    signedModelLevel ι ψ L Ω v P xL ((Algebra.ringChar_eq k L) ▸ odd) n ≅
      signedModelLevel ι ψ M Ω v Q xM ((Algebra.ringChar_eq k M) ▸ odd) n := by
  let x : Poly Ω m := X v
  let z := (loc Ω v) x
  have unitZ : IsUnit z := IsLocalization.Away.algebraMap_isUnit (S:=A Ω v) x
  have et := (KummerSign.cover_finiteEtale z unitZ (signedCoordinate_two v ((Algebra.ringChar_eq k Ω) ▸ odd))).1
  have : IsNormal (Spec (.of (A L v))) := isNormal_spec_of_isIntegrallyClosed _
  have : IsNormal (Spec (.of (A M v))) := isNormal_spec_of_isIntegrallyClosed _
  apply signedGeometryResidue_changeField (adj:=sectionRestrictionPush) (shV:=sectionRestrictionSheaf) (shT:=inferInstance)
    (B) ι ψ (signedCoordinateChange L Ω v) (signedCoordinateChange M Ω v) _ _
    ((loc Ω v) (map (algebraMap M Ω) Q)) _ _ xL xM (signedCoordinate_small v (B)) (signedCoordinate_small v (B)) odd _ _ z
    _ _ _ _ _ _ et n
  · exact (signedCoordinateChange_polynomial L Ω v P).trans (congrArg (loc Ω v) eqn)
  · exact signedCoordinateChange_polynomial M Ω v Q
  · simpa using signedCoordinateChange_polynomial L Ω v (X v)
  · simpa using signedCoordinateChange_polynomial M Ω v (X v)

end DimensionGrowth.BettiPhaseGraph
