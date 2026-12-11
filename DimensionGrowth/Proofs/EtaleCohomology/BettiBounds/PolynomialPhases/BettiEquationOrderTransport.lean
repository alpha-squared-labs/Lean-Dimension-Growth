/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierOrderRanks
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteCoordinateBound
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitChartCompactLine

/-! Transport the character-order compact rank along a change of affine
presentation. All precision maps and the original compactification are retained. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.BettiPhaseGraph
open EndpointOrthogonality EtaleLinearHom EtaleCompactSections EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
variable {Ω : Type} [Field Ω] {X Y : Scheme.{0}} {f : X ⟶ Spec (.of Ω)} {g : Y ⟶ Spec (.of Ω)}
    (C : TauCeti.Compactification f) (s : Y ⟶ X) [IsIso s] (w : s ≫ f = g)

theorem orderSystemRank_precomp (d : ℕ) (T : ℕᵒᵖ ⥤ ModSheaf X (O))
    (U : ℕᵒᵖ ⥤ ModSheaf Y (O)) (e : T ⋙ arithmeticPullback s (ModuleCat.{0} (O)) ≅ U) :
    orderSystemRank ι ψ C.j d T = orderSystemRank ι ψ (C.precomp s w).j d U := by
  have sq : IsPullback s (s ≫ C.j) C.j (𝟙 C.Xbar) := IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩
  let E := extensionByZero C.j (O)
  let E' := extensionByZero (C.precomp s w).j (O)
  let cmp : E ≅ arithmeticPullback s (ModuleCat.{0} (O)) ⋙ E' :=
    Functor.isoWhiskerLeft E (EndpointOrthogonality.identityPullbackIso (O) C.Xbar).symm ≪≫ extensionByZeroArithmeticIso sq (O)
  let a := Functor.isoWhiskerLeft T cmp ≪≫ Functor.isoWhiskerRight e E'
  let b := Functor.isoWhiskerRight a (fourierModuleCohomologyFunctor C.Xbar (O) d)
  exact ((ModuleCat.extendScalars (orderToCharacterField ι ψ)).mapIso (lim.mapIso b)).toLinearEquiv.finrank_eq

section Equations
open scoped Classical
open MvPolynomial
variable {m : ℕ} (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra L (Alg k)] [IsScalarTower k L (Alg k)]
    (E : Finset (Poly L m))
local notation "F" => E.image (MvPolynomial.map (algebraMap L (Alg k)))

omit [Fintype k] [Fintype L] [Algebra k L] [IsScalarTower k L (Alg k)] in
/-- The base extension of a nonempty finite-field equation model to the
chosen geometric ground field is nonempty as a scheme. -/
theorem geometricEquationRing_nontrivial [Nontrivial (equationRing E)] : Nontrivial (equationRing (F)) := by
  exact (equationRingBaseChange E (F) rfl).symm.toEquiv.nontrivial

/-- The scalar-extension map is linear over the finite field of definition
for the composite algebra structure on the geometric coordinate ring. -/
def equationDescentAlgHom :
    letI := ((algebraMap (Alg k) (equationRing (F))).comp (algebraMap L (Alg k))).toAlgebra
    equationRing E →ₐ[L] equationRing (F) := by
  letI := ((algebraMap (Alg k) (equationRing (F))).comp (algebraMap L (Alg k))).toAlgebra
  exact { equationDescentMap (k := k) L E with commutes' := equationDescentMap_base (k := k) L E }

end Equations
end DimensionGrowth.BettiPhaseGraph
