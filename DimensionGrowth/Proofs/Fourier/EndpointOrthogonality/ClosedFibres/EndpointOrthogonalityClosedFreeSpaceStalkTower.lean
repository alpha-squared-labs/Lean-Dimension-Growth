/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedFreeSpaceTowerTransition
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityRegularTowerLimit

/-! On the closed incidence chart all finite top stalk coordinates can be
chosen simultaneously for the original transitions. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] (r : A)
local notation "B" => Spec (.of A)
local notation "L" a:arg => Level k a
local notation "F" a:arg => levelSheaf r (finiteEtale_fibre k A r).1 a

/-- Restriction of coefficients and evaluation at a root identify each
residual character stalk with the regular module over the integral ring. -/
@[no_expose] def regularResidualStalk (x : (B)) (a : ℕ) :
    (Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj
      ((restrictCoeff (B) (modPow k a)).obj (F a)) ≅ regularLevelModule k a := by
  apply Nonempty.some
  let s := geometricPoint x
  let P := Scheme.pointSmallEtale s
  obtain ⟨φ,hφ⟩ := Spec.map_surjective s
  let Ω := SeparableClosure ((B).residueField x)
  let f : A →+* Ω := φ.hom
  let : Algebra k Ω := (f.comp (algebraMap k A)).toAlgebra
  have base (z : k) : f (algebraMap k A z) = algebraMap k Ω z := rfl
  obtain ⟨z,hz⟩ := exists_root k Ω (f r)
  let w := characterStalkEvaluation r (finiteEtale_fibre k A r).1 (universal k (ZMod (2^a))) f base ⟨z,hz⟩
  let e := (pointStalkOfEq hφ (F a)).symm ≪≫ w.toModuleIso
  let R := ModuleCat.restrictScalars.{0} (modPow k a)
  exact ⟨(P.sheafFiberCompIso R).app (F a) ≪≫ R.mapIso e⟩

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
open EllipticArtinSchreier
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
local notation "Φ" x:arg => (Scheme.pointSmallEtale (geometricPoint x)).sheafFiber (A := ModuleCat.{0} (Λ))
variable [Nontrivial (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))] [NeZero (2 : Alg k)]

/-- The actual geometric top stalk diagram is isomorphic, over the integral
group ring and with every transition, to the regular coefficient diagram. -/
@[no_expose] def closedIncidence_topStalkTower (x : (B)) :
    letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
    regularCoefficientDiagram k ≅ (H) ⋙ (Φ x) := by
  letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
  apply regularTowerIso
  · intro a
    have := E.closedIncidence_topTransition_epi h l D a
    exact inferInstanceAs (Epi ((Φ x).map ((H).map (homOfLE a.le_succ).op)))
  · intro a
    exact ⟨((Φ x).mapIso (E.closedIncidence_integralLevel_top h l D a) ≪≫ regularResidualStalk (k := k) (r) x a).symm⟩

/-- The inverse limit of the closed top stalks is free of rank one over the
integral group ring itself. -/
@[no_expose] def closedIncidence_topStalkLimit (x : (B)) :
    letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
    ModuleCat.of (Λ) (Λ) ≅ limit ((H) ⋙ (Φ x)) := by
  letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
  exact regularCoefficientLimit k ≪≫ HasLimit.isoOfNatIso (E.closedIncidence_topStalkTower h l D x)

/-- Every prescribed character gives precisely one coefficient line after
taking the true inverse limit in degree twice the free rank. -/
@[no_expose] def closedIncidence_topStalkSpecialization (x : (B)) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
    (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit ((H) ⋙ (Φ x))) ≅ ModuleCat.of Coeff Coeff := by
  letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
  exact (ModuleCat.extendScalars (specialize k ι ψ)).mapIso (E.closedIncidence_topStalkLimit h l D x).symm ≪≫
    FixedSquareEllipticOpen.extendRegularIso (specialize k ι ψ)

end DimensionGrowth.Endpoint
