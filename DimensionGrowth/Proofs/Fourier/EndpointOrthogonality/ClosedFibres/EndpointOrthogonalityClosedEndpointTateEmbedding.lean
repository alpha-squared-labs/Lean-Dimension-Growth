/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointTateParameter
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityProjectiveParameterTateLine

/-! The actual degree-two compact image of the original single-free-coordinate
character contains a copy of the additive coefficient group at every geometric point
of the incidence parameter, with no bound on its dimension. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleBaseChange ArtinSchreierTwist
attribute [local instance] chartCoefficientAlgebra HasDerivedCategory.standard
set_option maxHeartbeats 600000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k Λ : Type} [Field k] [Fintype k] [CommRing Λ] [Finite Λ] {n t : ℕ}
    (E : Endpoint k n 1 t) (h l : Vec k n) (D : Chart (Alg k) (t+2))
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "R" => chartRing (Z)
local notation "B" => Spec (.of (R))
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap (Alg k) (R)))
local notation "W" => standardLineBaseCompactification (Alg k) (R) (standardLineProjectiveCompactification (Alg k))
local notation "V" => E.closedIncidenceCompactification h l D (alg := E.closedIncidenceAlgebra h l D)
local notation "M" => ModuleCat.{0} Λ
local notation "r" => chartMap (Z) (E.scalarSlicePolynomial h l 0)
variable [Nontrivial (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))]
    (ψ : AddChar k Λ)
local notation "F" => E.freeChartCharacter h l (Z) Λ ψ
/-- The actual degree-two compact image on the masked incidence chart, with
the geometric-field structure supplied by its quotient and localization. -/
@[no_expose] def closedIncidenceTateSheaf : Sheaf (B).smallEtaleTopology M :=
  (chartCompactHigherImage (f := freeChartProjection (Z) 1) (V) Λ 2).obj (F)
local notation "H₂" => E.closedIncidenceTateSheaf h l D ψ
variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶
  Spec (.of (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))))

local notation "Φ" => (Scheme.pointSmallEtale (S := (B)) (Ω := Ω) s).sheafFiber (A := M)

/-- At every geometric point of the original incidence chart, a copy of
the finite additive coefficient ring injects into the second compact
higher stalk of the given residual phase. -/
theorem closedIncidenceOriginal_topEmbedding (m : ℕ) (unit : (m : Alg k) ≠ 0)
    (hm : ∀ x : Λ, m • x = 0) :
    ∃ a : Λ →+ ((Φ).obj (H₂) : M), Function.Injective a := by
  unfold closedIncidenceTateSheaf
  let : Algebra (Alg k) (R) := E.closedIncidenceAlgebra h l D
  have : LocallyOfFiniteType (g) := chartParameter_locallyOfFiniteType (Z)
  obtain ⟨b, inj⟩ := projectiveTate_stalkEmbedding (Alg k) (g) m unit (ModuleCat.of Λ Λ) hm s
  obtain ⟨c⟩ := residualCover_ordinaryHigher_stalk (r) (finiteEtale_fibre k _ (r)).1 ψ (W).p 2 s
  let e := ((Φ).mapIso
    (E.closedIncidenceOriginal_projectiveHigher h l D ψ 1) ≪≫ c).symm.toLinearEquiv.toAddEquiv
  exact ⟨e.toAddMonoidHom.comp b,e.injective.comp inj⟩

/-- In characteristic two, the original degree-two stalk is nontrivial
for every nontrivial finite coefficient ring at every geometric parameter. -/
theorem closedIncidenceOriginal_topNontrivial [CharP Λ 2] [Nontrivial Λ] [NeZero (2 : Alg k)] :
    Nontrivial ((Φ).obj (H₂) : M) := by
  obtain ⟨a, inj⟩ := E.closedIncidenceOriginal_topEmbedding h l D ψ s 2
    (by simpa using (NeZero.ne (2 : Alg k))) CharTwo.two_nsmul
  exact inj.nontrivial

end DimensionGrowth.Endpoint
