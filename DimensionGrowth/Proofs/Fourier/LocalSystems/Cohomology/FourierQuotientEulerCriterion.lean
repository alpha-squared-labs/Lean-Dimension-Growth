/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveInducedCharacterTests
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveInducedCharacterTests

/-! The modular induction test computes the conductor for all residual
sheaves that factor through the same unramified quotient. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Module TauCeti
open scoped WithZero MonoidAlgebra Classical
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q)
    (C : CommonConductorCover Q)
local notation "F₀" => RatFunc (Alg k)
local notation "κ" => IsLocalRing.ResidueField Q.R
local notation "Γ" => Gal(C.N/(F₀))
local notation "res" => (AlgEquiv.restrictNormalHom (F := F₀) (K₁ := GenericPoint (Alg k)) C.N)

/-- The character tests annihilate the Euler defect of the whole group of
classes over the original finite coefficient field. -/
theorem CommonConductorCover.eulerDefect_zero_of_characterTests
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker) (odd : ringChar k ≠ 2)
    (tests : InducedCurveCharacterTests D C) : C.eulerDefect D descends odd = 0 := by
  apply (C.eulerDefect_eq_zero_iff_induced D descends odd).mpr
  intro H cyc hc A
  have zero := residualInvariant_zero_of_simples ((C.eulerDefect D descends odd).comp (indK0 (κ) H))
    (inducedSimple_of_characterTests H cyc _ (C.eulerDefect_inducedUnit D descends odd H) (by
      intro S _ _ _ χ nt
      exact C.eulerDefect_of_coinducedCharacter D descends odd H S χ (tests H cyc hc S χ nt)))
  exact DFunLike.congr_fun zero (residualClass A)

end DimensionGrowth.Fourier
