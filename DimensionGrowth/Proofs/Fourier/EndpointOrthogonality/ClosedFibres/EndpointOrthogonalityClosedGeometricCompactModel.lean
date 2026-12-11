/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineEtaleShift
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineGeometricFibre
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointResidualCover
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitChartCompactLine

/-! The actual compactified coefficient sheaf on a closed geometric fibre,
including changes of algebraically closed field of arbitrary transcendence
degree. The argument uses cartesian open immersions and ambient isomorphisms. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange EtaleCompactSections.ParameterProjectiveLine
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Λ : Type} [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ
local notation "pb" f:arg => arithmeticPullback f M
local notation "C" X:arg N:arg => (constantSheaf (Scheme.smallEtaleTopology X) M).obj N
local notation "T" K:arg => standardLineProjectiveCompactification K
local notation "U" K:arg => Spec (.of (Polynomial K))
local notation "B" K:arg => Spec (.of K)

variable {X Y S : Scheme.{0}} {π : X ⟶ Y} (V : TauCeti.Compactification π)
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{0} Λ)) (s : S ⟶ Y) (N : ModuleCat.{0} Λ)

/-- If the pulled residual sheaf is constant on a parameter change, the
actual compactified coefficients there are isomorphic to the restriction
of the compactified constant sheaf with this module. -/
@[no_expose] def closedCompact_restrictConstant (e : (pb s).obj G ≅ C S N) :
    (pb (pullback.fst V.p s)).obj ((extensionByZero V.j Λ).obj ((pb π).obj G)) ≅
      (pb (pullback.fst V.p s)).obj ((extensionByZero V.j Λ).obj (C X N)) := by
  let a := pullback.fst π s
  let b := pullback.snd π s
  let h := (arithmeticPullbackSquare M π s a b pullback.condition).app G ≪≫
    (pb b).mapIso e ≪≫ arithmeticPullbackConstant M b N ≪≫ (arithmeticPullbackConstant M a N).symm
  let q := extensionByZeroArithmeticIso (V.isPullback_baseChange s) Λ
  exact q.app _ ≪≫ (extensionByZero (V.baseChange s).j Λ).mapIso h ≪≫ (q.app _).symm

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
local notation "φ" => algebraMap K Ω
local notation "g" => Spec.map (CommRingCat.ofHom (φ))
local notation "i" => projectiveFieldMap (φ)
local notation "E" K:arg => (extensionByZero (T K).j Λ).obj (C (U K) N)

private def geometricFieldCompactConstant : (pb (i)).obj (E K) ≅ E Ω := by
  have q : IsPullback (affineFieldMap (φ)) (T Ω).j (T K).j (i) := by
    rw [standardLineProjective_chart_of_commRing,standardLineProjective_chart_of_commRing]
    exact projectiveFieldMap_polynomialChart_cartesian _ false
  exact (extensionByZeroArithmeticIso q Λ).app _ ≪≫
    (extensionByZero (T Ω).j Λ).mapIso (arithmeticPullbackConstant M _ N)

/-- On any cartesian presentation of the projective fibre the actual compact
higher sheaf with finite or infinite constant coefficients agrees in every
degree with the chosen projective model over the new field. -/
@[no_expose] def geometricField_compactHigher {V : Scheme.{0}} {a : V ⟶ (T K).Xbar}
    {p : V ⟶ B Ω} (q : IsPullback a p (T K).p (g)) (d : ℕ) :
    ((push p Λ).rightDerived d).obj ((pb a).obj (E K)) ≅
      (chartCompactHigherImage (T Ω) Λ d).obj (C (U Ω) N) := by
  let q₀ : IsPullback (i) (T Ω).p (T K).p (g) := projectiveFieldMap_cartesian
  let e := q.isoIsPullback _ _ q₀
  have ep : e.hom ≫ (T Ω).p = p := q.isoIsPullback_hom_snd _ _ q₀
  have ea : e.hom ≫ (i) = a := q.isoIsPullback_hom_fst _ _ q₀
  have vertical : IsPullback p e.hom (𝟙 _) (T Ω).p :=
    IsPullback.of_vert_isIso ⟨(Category.comp_id p).trans ep.symm⟩
  let v := (eqToIso (congrArg (fun h ↦ (pb h).obj (E K)) ea.symm)) ≪≫
    (arithmeticPullbackComp M e.hom (i)).app _ ≪≫ (pb e.hom).mapIso (geometricFieldCompactConstant N K Ω)
  exact ((push p Λ).rightDerived d).mapIso v ≪≫ ((etaleParameterHigherIso vertical Λ d).app _).symm ≪≫
    (identityPullbackIso Λ (B Ω)).app _

end DimensionGrowth.EndpointOrthogonality
