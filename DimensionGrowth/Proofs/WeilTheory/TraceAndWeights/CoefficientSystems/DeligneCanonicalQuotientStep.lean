/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneChartSelectorBaseChange
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleBoundaryImmersion

/-! Every successive exterior in the prescribed support tree has an actual
closed affine complement in the polynomial unit chart over the residue
field. The quotient retains the same polynomial phase and unit. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {n : ℕ}
    (I : Ideal (Poly F n)) (Q : Poly F n) (S : Set (Vec Ω n))
local notation "g" I:arg => localizedPolynomialMap I Q
local notation "chart" I:arg => Spec.map (CommRingCat.ofHom (g I))

def supportEquationIdeal (F : Type) [Field F] [Algebra F Ω] (S : Set (Vec Ω n)) : Ideal (Poly F n) :=
  (vanishingIdeal Ω S).comap (MvPolynomial.map (algebraMap F Ω))

theorem supportExterior_chart (G : Ideal (Poly F n)) :
    (chart G) ⁻¹ᵁ supportExterior F S = equationExterior (g G) (supportEquationIdeal F S) := by
  ext p
  change (¬ (supportEquationIdeal F S) ≤ p.asIdeal.comap (g G)) ↔ ¬ (supportEquationIdeal F S).map (g G) ≤ p.asIdeal
  rw [Ideal.map_le_iff_le_comap]

theorem localizedEquation_absorb (J : Ideal (Poly F n)) :
    equationExterior (g I) J = equationExterior (g I) (I ⊔ J) := by
  have v : I.map (g I) = ⊥ := by rw [localizedPolynomialMap,←Ideal.map_map,Ideal.map_quotient_self,Ideal.map_bot]
  ext x
  change (¬ J.map (g I) ≤ x.asIdeal) ↔ ¬ (I ⊔ J).map (g I) ≤ x.asIdeal
  rw [Ideal.map_sup,v,bot_sup_eq]

/-- The inclusion of the next recursive closed ambient, even if its ring
vanishes. -/
abbrev supportClosedChartMap :=
  Spec.map (CommRingCat.ofHom (boundaryQuotientMap I (I ⊔ supportEquationIdeal F S) le_sup_left Q))

theorem supportClosedChart_complement :
    Set.range (((chart I) ⁻¹ᵁ supportExterior F S).ι.base) = (Set.range (supportClosedChartMap I Q S).base)ᶜ := by
  rw [supportExterior_chart Q S I,localizedEquation_absorb I Q (supportEquationIdeal F S)]
  exact boundaryQuotientMap_complement I (I ⊔ supportEquationIdeal F S) le_sup_left Q

theorem supportClosedChartMap_fac : supportClosedChartMap I Q S ≫ (chart I) = (chart (I ⊔ supportEquationIdeal F S)) := by
  rw [supportClosedChartMap,←Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun x ↦ boundaryQuotientMap_class I (I ⊔ supportEquationIdeal F S) le_sup_left Q x

theorem pull_on_supportClosedChart (T : OpenClosedCut (Spec (.of (Poly F n)))) :
    (T.pull (chart I)).pull (supportClosedChartMap I Q S) = T.pull (chart (I ⊔ supportEquationIdeal F S)) := by
  rw [OpenClosedCut.pull_comp,supportClosedChartMap_fac]

end DimensionGrowth.Deligne
