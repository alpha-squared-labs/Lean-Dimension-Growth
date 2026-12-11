/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareProjective
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantModelSpecialization

/-! The pure geometric square centre over an arbitrary number field.
The zero residual cubic is preserved at the same prime as the rank of the
centre. At that prime both the square centre and a shear removing the
entire residual are defined over the residue field. -/

public noncomputable section
open MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

@[expose] def ternaryPureSquareCentre {k : Type} [Field k] (M : NormalForms k 3 5) : Prop :=
  ternaryProjectionRank 1 M ∧ M.residual=0

theorem fiveTernary_pureSquare_tests : NormalSystemTests 3 5 (fun _ _ ↦ ternaryPureSquareCentre) := by
  intro R _ Q G
  obtain ⟨V,ranks⟩ := fiveTernary_rankOutputTests 1 (by decide) R Q
  refine ⟨V ∪ G.support.image G.coeff,?_⟩
  rintro k l _ _ _ _ α β same M N outputs output' residual residual' ⟨rank,pure⟩
  exact ⟨ranks k l α β (fun v hv ↦ same v (Finset.mem_union_left _ hv)) M N outputs output' rank,
    residual'.symm.trans (coefficientTests G α β (fun v hv ↦ same v (Finset.mem_union_right _ hv)) (residual.trans pure))⟩

/-- The whole pure rank-one family satisfies the sharp height estimate,
even when the presentation is only geometric and there are additional
vertex directions in the original ambient space. -/
theorem fiveTernary_pureSquare_projective (good : Claim.goodReduction) (budget : Claim.arithmeticDisplacementBudget)
    (diff : Claim.twoPrimeDifference) (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ geomNormal F 3 5 ternaryPureSquareCentre) := by
  refine fiveTernary_projective_of_systemRows (fun _ _ ↦ ternaryPureSquareCentre)
    fiveTernaryNonopposite_quarter ?_ good budget diff K n ?_
  · obtain ⟨p,z,b,C,cp,rows⟩ := fiveTernary_squareZero_deletedRows
    refine ⟨p,z,b,C,cp,?_⟩
    intro k _ _ F large hom geom
    have char : 3<ringChar k := lt_of_le_of_lt (le_max_left ..) large
    let : NeZero (2:k) := ⟨Ring.two_ne_zero (by omega)⟩
    obtain ⟨e,form⟩ := fiveTernary_rankOne_pureFrame F hom geom
    exact rows k F large hom ⟨e,fun a x ↦ by simpa using form a x⟩
  · obtain ⟨D,cert⟩ := normalPresentation_systemCertificate K n 3 5 _ fiveTernary_pureSquare_tests
    refine ⟨D,?_⟩
    rintro F T big hom width g geo ⟨M,model,pure⟩
    obtain ⟨z,nz,sz,keep⟩ := cert F T big hom width geo M model
    refine ⟨z,nz,sz,?_⟩
    intro l _ ρ good
    obtain ⟨integral,_,N,present,_,transfer⟩ := keep l ρ good
    exact ⟨integral,N,present,transfer pure⟩

end DimensionGrowth
