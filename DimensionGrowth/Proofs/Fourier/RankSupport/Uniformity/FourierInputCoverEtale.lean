/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierInputCoverOpen
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierInputCoverDescent
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierInputCoverLift

/-! Trace descent on the punctured frequency chart of the covering input. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open ArtinSchreierTwist
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type} [CommRing A] [Nontrivial A] (ξ : A) (k : Type) [Field k] [Fintype k] [Algebra k A]
local notation "q" => Fintype.card k
local notation "Cov" => AdjoinRoot (infinityFinitePolynomial (q) ξ (-1 : Aˣ))
local notation "Freq" R:arg => Localization.Away (Polynomial.X+1 : Polynomial R)
local notation "ξB" => algebraMap A (Cov) ξ
local notation "c₀" => algebraMap A (Freq A) ξ
local notation "c₁" => algebraMap (Cov) (Freq (Cov)) (ξB)
local notation "W₀" => Localization.Away (c₀)
local notation "W₁" => Localization.Away (c₁)
local notation "j₀" => Spec.algebraMap (Freq A) (W₀)
local notation "j₁" => Spec.algebraMap (Freq (Cov)) (W₁)
local notation "g" => Spec.map (CommRingCat.ofHom (frequencyShift_chartOpenMap (Cov) ξ))
local notation "π" => Spec.map (CommRingCat.ofHom (frequencyShift_chartMap A (Cov)))
local notation "d" => Spec.algebraMap A (Cov)
local notation "b₁" => Spec.algebraMap (Cov) (Freq (Cov))
local notation "a₀" => Spec.algebraMap A (Freq A)
local notation "x" => (IsLocalization.Away.algebraMap_isUnit (S := (W₀)) (c₀)).unit
local notation "y" => Units.map (algebraMap A (W₀)).toMonoidHom (-1 : Aˣ)
local notation "r" => (((x)⁻¹ * (y) : (W₀)ˣ) : (W₀))
variable [Nontrivial (Localization.Away (algebraMap A (Localization.Away (Polynomial.X+1 : Polynomial A)) ξ))]
local notation "C" => siteObject k (r) (finiteEtale_fibre k (W₀) (r)).1
omit [Nontrivial A] [Nontrivial (W₀)] in
private theorem punctureComposite : (j₀) ≫ (a₀) = Spec.algebraMap A (W₀) := by
  rw [← Spec.map_comp]
  exact congrArg (fun f : A →+* (W₀) => Spec.map (CommRingCat.ofHom f)) (IsScalarTower.algebraMap_eq A (Freq A) (W₀)).symm

omit [Nontrivial A] [Nontrivial (W₀)] in
private theorem unitBase : algebraMap A (W₀) ξ = (↑(x) : (W₀)) := by
  rw [IsScalarTower.algebraMap_apply A (Freq A) (W₀)]
  exact (IsLocalization.Away.algebraMap_isUnit (S := (W₀)) (c₀)).unit_spec.symm

/-- On the interior of the covering frequency chart the map to the base is
the same Artin–Schreier finite étale cover, up to isomorphism over the base. -/
theorem frequencyShift_chartOpenFiniteEtale :
    IsFinite (g) ∧ Etale (g) ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank (g) (q) := by
  let sq := frequencyShift_chartOpenSquare (B := (Cov)) ξ
  have sq' := sq.paste_horiz (frequencyShift_chartSquare A (Cov))
  rw [punctureComposite ξ] at sq'
  have sqC := phaseReciprocalSquare k ξ (-1 : Aˣ) (x) (unitBase ξ)
  let E := sq'.isoIsPullback _ _ sqC
  have agrees : E.hom ≫ (C).hom = (g) := sq'.isoIsPullback_hom_snd _ _ sqC
  have fin : IsFinite (g) := MorphismProperty.of_isPullback sq (frequencyShift_coverChartFinite (q) Fintype.card_pos ξ)
  have et : Etale (g) := by rw [← agrees]; infer_instance
  have rank : Stacks.Morphisms.IsFiniteLocallyFreeOfRank (d) (q) :=
    (Stacks.Morphisms.isFiniteLocallyFreeOfRank_specMap_iff_module A (Cov) (q)).2
      (Module.isFiniteLocallyFreeOfRank_of_basis (infinityFiniteBasis (q) ξ (-1) Fintype.card_pos))
  exact ⟨fin,et,Stacks.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback sq'⟩

variable (Λ : Type) [CommRing Λ] (unit : IsUnit (Fintype.card k : Λ)) (tors : IsAddTorsion Λ)
    (K : DerivedCategory (EtaleModules.{0,0} Λ (Spec (CommRingCat.of (Localization.Away
      (algebraMap A (Localization.Away (Polynomial.X+1 : Polynomial A)) ξ))))))
    (z : GeometricPoint (Spec (CommRingCat.of (Localization.Away (Polynomial.X+1 : Polynomial A)))))
    (zero : (Spec.preimage z.hom).hom (algebraMap A (Localization.Away (Polynomial.X+1 : Polynomial A)) ξ) = 0)
    (n : ℤ)
local notation "z₁" => frequencyShift_coverLift (q) Fintype.card_pos ξ z zero
local notation "pf" f:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f
local notation "pb" f:arg => etaleModuleDerivedInverseImage.{0,0} Λ f

include unit tors in
/-- It suffices to test the pullback of the actual integrand at the single
lift on the shifted frequency chart of the compactified input cover. -/
theorem frequencyShift_chartOpenDescent
    (hz : IsZero ((Scheme.pointSmallEtale (z₁).hom).sheafFiber.obj ((DerivedCategory.homologyFunctor _ n).obj
      ((pf (j₁)).obj ((pb (g)).obj K))))) :
    IsZero ((Scheme.pointSmallEtale z.hom).sheafFiber.obj ((DerivedCategory.homologyFunctor _ n).obj
      ((pf (j₀)).obj K))) := by
  obtain ⟨fin,et,rank⟩ := frequencyShift_chartOpenFiniteEtale ξ k
  let O := DerivedCategory.homologyFunctor (EtaleModules.{0,0} Λ (Spec (.of (Freq A)))) n ⋙
    (Scheme.pointSmallEtale z.hom).sheafFiber
  let e := frequencyShift_coverLiftStalkIso (q) Fintype.card_pos ξ z zero Λ ((pf (j₁)).obj ((pb (g)).obj K)) n
  exact frequencyTrace_boundary Λ (g) (q) unit (j₀) (j₁) (π)
    (frequencyShift_chartOpenSquare (B := (Cov)) ξ).w.symm tors K O (hz.of_iso e)

end DimensionGrowth.Fourier
