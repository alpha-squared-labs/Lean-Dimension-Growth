/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointIncidence

/-! A compactification of the original single-coordinate incidence projection
on which the integral of the unmodified endpoint character is its residual
character placed in degree two. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections ArtinSchreierTwist
attribute [local instance] chartCoefficientAlgebra HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n t : ℕ} (E : Endpoint k n 1 t)
  (h l : Vec k n) (D : Chart (Alg k) (t+2))
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "R" => chartRing (Z)
local notation "B" => Spec (.of (R))
local notation "K" => Alg k
local notation "π" => standardCompactLineProjection (R)
local notation "v" => freeChartProjection (Z) 1
local notation "W" => standardLineBaseCompactification (Alg k) (R) (standardLineProjectiveCompactification (Alg k))
local notation "e" => (MvPolynomial.uniqueAlgEquiv (R) (Fin 1)).symm
local notation "s" => Spec.map (CommRingCat.ofHom (e).toRingHom)

omit [Fintype k] in
private theorem single_over : (s) ≫ (π) = (v) := by
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (e).commutes))

private instance single_iso : IsIso (s) := by
  have : IsIso (CommRingCat.ofHom (e).toRingHom) := (ConcreteCategory.isIso_iff_bijective _).mpr (e).bijective
  infer_instance

/-- Natural algebra of the actual incidence chart over the geometric
coefficient field, with the equations quotiented and the mask inverted. -/
@[implicit_reducible] def closedIncidenceAlgebra : Algebra (Alg k) (R) :=
  ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
variable [alg : Algebra (Alg k) (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))]

/-- The projective completion of the original one-coordinate chart obtained
from the geometric line by base change and the single-variable isomorphism. -/
@[no_expose] def closedIncidenceCompactification : TauCeti.Compactification (v) :=
  (W).precomp (s) (single_over E h l D)

local notation "V" => E.closedIncidenceCompactification h l D
variable [Nontrivial (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))]
  {Λ : Type} [Field Λ] [Finite Λ] [CharP Λ 2] [NeZero (2 : Alg k)] (ψ : AddChar k Λ)
local notation "M" => ModuleCat.{0} Λ
local notation "pb" f:arg => arithmeticPullback f M
local notation "r" => chartMap (Z) (E.scalarSlicePolynomial h l 0)
local notation "G" => characterSheaf (r) (finiteEtale_fibre k _ (r)).1 ψ
local notation "F" => E.freeChartCharacter h l (Z) Λ ψ

/-- Integration of the original endpoint character on the entire finite
incidence chart, with its residual phase left as a sheaf on that chart. -/
@[no_expose] def closedIncidenceOriginal_compactShift
    [fd : @Module.Finite (Alg k) (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l))) _ _
      (@Algebra.toModule _ _ _ _ alg)] :
    (chartCompactImage (V) Λ).obj (F) ≅
      (DerivedCategory.Plus.singleFunctor (Sheaf (B).smallEtaleTopology M) 2).obj (G) := by
  let w := single_over E h l D
  let c := ((arithmeticPullbackComp M (s) (π)).app (G)).symm ≪≫
    eqToIso (congrArg (fun u ↦ (pb u).obj (G)) w) ≪≫ E.incidenceChart_characterPullback h l D ψ
  let ext := compactInteriorIso (W) (s) w Λ ((pb (π)).obj (G)) ≪≫ (extensionByZero (V).j Λ).mapIso c
  exact (relativeImage (W).p Λ).mapIso ext.symm ≪≫
    @closedLineArtinFieldResidual_compactShift (Alg k) (R) Λ _ _ _ _ alg fd _ _ _ (G)
      (closedCharacter_geometricStalk_finite (r) (finiteEtale_fibre k _ (r)).1 ψ)

end DimensionGrowth.Endpoint
