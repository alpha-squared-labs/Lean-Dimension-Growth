/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagramComparison
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityLocallyClosedCompactModule

/-! On the open of a low-dimensional geometric phase the finite-ring
construction used by its actual rank agrees with restriction of the integral
diagram on the ambient affine scheme, including all successor maps. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k R : Type} [Field k] [Fintype k] [CommRing R] [Nontrivial R] [Algebra k R]
    (r : R) {U : Scheme.{0}} (w : U ⟶ Spec (.of R)) [IsOpenImmersion w]
local notation "Λ" => Integral k
local notation "L" a:arg => Level k a
local notation "phaseF" a:arg => levelSheaf r (finiteEtale_fibre k R r).1 a
local notation "T" => fourierIntegralLevelDiagram (k := k) r
local notation "res" B:arg => etaleModuleOpenRestriction w B
local notation "aRes" B:arg => arithmeticPullbackOpenRestriction (ModuleCat.{0} B) w
local notation "levelsOnOpen" => fourierIntegralCoefficientDiagram (fun a ↦
  (arithmeticPullback w (ModuleCat.{0} (L a))).obj (phaseF a)) (fourierOpenCharacterReduction (k := k) r w)

/-- Changing each pulled-back finite sheaf to the open-restriction
description conjugates precisely the transition specified on the open. -/
@[no_expose] def openCharacterRestrictionTower : (levelsOnOpen) ≅ (T) ⋙ (res (Λ)) := by
  let e (a : ℕ) := (restrictCoeff U (modPow k a)).mapIso ((aRes (L a)).app (phaseF a))
  let f := NatTrans.ofOpSequence (F := levelsOnOpen) (G := (T) ⋙ (res (Λ))) (fun a ↦ (e a).hom) (by
    intro a
    simp only [fourierIntegralCoefficientDiagram,Functor.ofOpSequence_map_homOfLE_succ,
      Functor.comp_map,fourierIntegralLevelDiagram_map_succ]
    apply Sheaf.hom_ext
    ext V x
    let u := ((aRes (L a)).app (phaseF a))
    let v := ((aRes (L (a+1))).app (phaseF (a+1)))
    let m := (res (L (a+1))).map (changeCharacterSheaf (reduce k a.le_succ) r
      (finiteEtale_fibre k R r).1 _ _ (change_universal k _))
    change u.hom.hom.app V (u.inv.hom.app V (m.hom.app V (v.hom.hom.app V x))) = _
    exact ConcreteCategory.congr_hom (congrArg (fun q ↦ q.hom.app V) u.inv_hom_id) _)
  have (a : ℕᵒᵖ) : IsIso (f.app a) := inferInstanceAs (IsIso (e a.unop).hom)
  have := NatIso.isIso_of_isIso_app f
  exact asIso f

/-- The finite-level open compactification tower and the compact groups of
the integral restriction agree on every compactification of the open. -/
@[no_expose] def openCharacterCompactDiagram {Y : Scheme.{0}} (j : U ⟶ Y) [IsOpenImmersion j] (d : ℕ) :
    fourierOpenAdicDiagram (k := k) r w j d ≅ (T) ⋙ (res (Λ)) ⋙ fourierCompactModuleFunctor j (Λ) d :=
  (fourierOpenIntegralLevelDiagram_compactIso (k := k) j r w d).symm ≪≫
    Functor.isoWhiskerRight (openCharacterRestrictionTower (k := k) r w) _

end DimensionGrowth.EndpointOrthogonality
