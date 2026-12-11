/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityEtaleLineProjection
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitChartCompactLine
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientSquare
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactConstantCoefficients

/-! Higher compact images at their original precision and after restricting
the same coefficient to the common integral group ring. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleLinearHom EtaleBaseChange DerivedComparison
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R L : Type} [CommRing R] [CommRing L] (h : R →+* L)
    {X S : Scheme.{0}} (p : X ⟶ S)
local notation "res" Y:arg => restrictCoeff Y h
local notation "P" A:arg => push p A

/-- All higher direct images commute with restricting scalars along an
arbitrary coefficient ring map, naturally in the sheaf. -/
@[no_expose] def higherImageRestrictCoefficients (d : ℕ) :
    (P L).rightDerived d ⋙ (res S) ≅ (res X) ⋙ (P R).rightDerived d := by
  letI (Y : Scheme.{0}) : (res Y).IsRightAdjoint := (coeffAdj Y h).isRightAdjoint
  letI (Y : Scheme.{0}) : (res Y).IsLeftAdjoint := (coinductionAdj h Y).isLeftAdjoint
  letI (Y : Scheme.{0}) : (res Y).Additive := ⟨by intros; rfl⟩
  let e : (P L) ⋙ (res S) ≅ (res X) ⋙ (P R) := Iso.refl _
  have := deriveSquare_isIso_of_acyclic (P L) (res S) (res X) (P R) e (by
    intro I _ n hn
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    let U := sheafCompose S.smallEtaleTopology (forget₂ (ModuleCat.{0} L) AddCommGrpCat.{0})
    have z := U.map_isZero ((P L).isZero_rightDerived_obj_injective_succ n I)
    let c := moduleHigherUnderlyingIso p ((res X).obj I) (n+1) ≪≫
      (moduleHigherUnderlyingIso p I (n+1)).symm
    let V := sheafCompose S.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})
    apply (IsZero.iff_id_eq_zero _).mpr
    apply V.map_injective
    exact (z.of_iso c).eq_of_src _ _) d
  exact asIso (deriveSquare e.hom d)

variable {B : Scheme.{0}} {f : X ⟶ B} (C : TauCeti.Compactification f)

/-- The comparison for the project's actual compact functor, retaining
the smaller ring's action on the higher sheaf. -/
@[no_expose] def compactHigherRestrictCoefficients (d : ℕ) :
    chartCompactHigherImage C L d ⋙ (res B) ≅ (res X) ⋙ chartCompactHigherImage C R d :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (higherImageRestrictCoefficients h C.p d) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (compactRestrictScalarsIso C.j h) _ ≪≫
    Functor.associator _ _ _

end DimensionGrowth.EndpointOrthogonality
