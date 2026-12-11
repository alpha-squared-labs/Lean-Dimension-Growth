/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFiniteSheafMorphisms
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityRegularSheafQuotients

/-! The original highest compact-image tower on the geometric incidence
chart is the residual character tower in the category of module sheaves. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    (r : A) [IsNoetherian (Spec (.of A))]
local notation "S" => Spec (.of A)
local notation "Λ" => Integral k
local notation "L" n:arg => Level k n
local notation "U" => fourierIntegralLevelDiagram (k := k) r
local notation "st" x:arg => geometricStalks (S) (Λ) x
/-- On a Noetherian parameter scheme, levelwise residual sheaves with
surjective transitions admit simultaneous coordinates over the entire base. -/
@[no_expose] def regularResidualSheafTowerIso (T : ℕᵒᵖ ⥤ ModSheaf (S) (Λ))
    (epi : ∀ n : ℕ, Epi (T.map (homOfLE n.le_succ).op))
    (co : ∀ n : ℕ, Nonempty (T.obj (op n) ≅ (U).obj (op n))) : T ≅ (U) := by
  let coords (n : ℕ) (x : (S)) : (st x).obj (T.obj (op n)) ≅ regularLevelModule k n :=
    (st x).mapIso (co n).some ≪≫ regularResidualStalk (k := k) r x n
  apply scalarQuotientTowerIso T (U) (fun n ↦ 2^n)
  · intro n
    have := epi n
    exact regularSheaf_scalarQuotient _ n (fun x ↦ ⟨coords (n+1) x⟩) (fun x ↦ ⟨coords n x⟩)
  · exact phaseLevel_scalarQuotient r
  · intro n
    let F := T.obj (op n)
    let G := levelSheaf r (finiteEtale_fibre k A r).1 n
    have : Finite ↑(regularLevelModule k n) := finite_level k n
    have homFin : Finite (F ⟶ (U).obj (op n)) := finiteHom_toRestrictedLocalSystem (modPow k n) F G
      (characterSheaf_isLocallyLine r (finiteEtale_fibre k A r).1 (universal k (ZMod (2^n))))
      (fun x ↦ Finite.of_equiv _ (coords n x.val).symm.toLinearEquiv.toEquiv)
      (fun x ↦ Finite.of_equiv _ (regularResidualStalk (k := k) r x.val n).symm.toLinearEquiv.toEquiv)
    exact Finite.of_injective (fun e : F ≅ (U).obj (op n) ↦ e.hom) (fun _ _ hw ↦ Iso.ext hw)
  · exact co

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleLinearHom ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
    (h l : Vec k n) (D : Chart (Alg k) (t+2))
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "R" => chartRing (Z)
local notation "B" => Spec (.of (R))
local notation "r" => chartMap (Z) (E.scalarSlicePolynomial h l 0)
local notation "P" => MvPolynomial.map (chartMap (Z)) (E.freeVariablePolynomial h l)
local notation "C" => freeSpaceLineModel (Alg k) (R) f
local notation "Λ" => Integral k
local notation "H" => fourierIntegralLevelDiagram (k := k) (P) ⋙ chartCompactHigherImage (C) (Λ) (2*f)
local notation "T" => fourierIntegralLevelDiagram (k := k) (r)
variable [Nontrivial (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))] [NeZero (2 : Alg k)]

/-- Isomorphism on the whole original closed parameter chart, commuting
with every prescribed transition, before applying any realization. -/
@[no_expose] def closedIncidence_topSheafTower :
    letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
    (H) ≅ (T) := by
  letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
  have : LocallyOfFiniteType (Spec.algebraMap (Alg k) (R)) := chartParameter_locallyOfFiniteType (Z)
  have : IsNoetherian (B) := { __ := LocallyOfFiniteType.isLocallyNoetherian (Spec.algebraMap (Alg k) (R)) }
  exact regularResidualSheafTowerIso (r) (H) (E.closedIncidence_topTransition_epi h l D)
    (fun a ↦ ⟨E.closedIncidence_integralLevel_top h l D a⟩)

/-- A common realization on the parameter, followed by the actual inverse
limit, identifies the original top term and the residual coefficient. -/
@[no_expose] def closedIncidence_topRealizedLimit {A : Type*} [Category* A] [HasLimitsOfShape ℕᵒᵖ A]
    (V : ModSheaf (B) (Λ) ⥤ A) :
    letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
    limit ((H) ⋙ V) ≅ limit ((T) ⋙ V) := by
  letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
  exact HasLimit.isoOfNatIso (Functor.isoWhiskerRight (E.closedIncidence_topSheafTower h l D) V)

end DimensionGrowth.Endpoint
