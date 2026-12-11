/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurveFunctionFieldBrauer
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldCartierPicard
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePencilBoundaryLocalization

/-! Degree on the compact mod-two cohomology of a punctured geometric
component, with all remaining hypotheses expressed on Cartier divisors. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [IsAlgClosed k] {U C : Scheme.{0}} [IsIntegral C]
  (j : U ⟶ C) [IsOpenImmersion j] (f : C ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  [Finite {x : C // x ∉ Set.range j}]
  (dim : topologicalKrullDim C = 1)
  (deg : Sheaf.H.{0} (etaleCartierSequence C).X₃ 0 →+ ℤ)
  (principal : ∀ a, deg (principalEtaleCartierDivisor C a) = 0)
  {p : Sheaf.H.{0} (etaleCartierSequence C).X₃ 0} (one : deg p = 1)
  (parity : ∀ d, deg d = 0 → ∃ (e : Sheaf.H.{0} (etaleCartierSequence C).X₃ 0)
    (a : Additive C.functionFieldˣ), d = 2 • e + principalEtaleCartierDivisor C a)
  (ht : ∀ a : Sheaf.H.{0} (etaleCartierSequence C).X₃ 1, 2 • a = 0 → a = 0)
  (two : IsUnit (2 : Γ(C,⊤)))

/-- The compact class of a divisor on the complete component is the
unique preimage of its Kummer class under the finite-puncture comparison. -/
def compactModTwoComparison :
    compactCohomology j (constantModTwoModule U) 2 ≃+
      Sheaf.H.{0} ((constantSheaf C.smallEtaleTopology AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (ZMod 2))) 2 :=
  AddEquiv.ofBijective (Sheaf.H.map (compactModTwoInclusion j) 2)
    (compactConstantCohomology_finiteBoundary j f _ 0)

/-- A normalized trace on the punctured component, using the divisor
degree, divisibility in degree zero and two-torsion freeness of divisor H¹. -/
def compactDegreeOfCartier : compactCohomology j (constantModTwoModule U) 2 ≃+ ZMod 2 :=
  (compactModTwoComparison k j f).trans (modTwoTopDegreeOfCartier C deg principal one parity two (by
    intro b hb
    let e := geometricCartierBrauerEquiv f dim
    apply e.symm.injective
    rw [map_zero]
    exact ht _ (by rw [← map_nsmul,hb,map_zero])))

/-- On the compact class of a Cartier divisor the trace is its degree modulo two. -/
theorem compactDegreeOfCartier_divisor (d : Sheaf.H.{0} (etaleCartierSequence C).X₃ 0) :
    compactDegreeOfCartier k j f dim deg principal one parity ht two
      ((compactModTwoComparison k j f).symm (modTwoChernClass C two
        (Sheaf.H.δ (etaleCartierSequence_shortExact C) 0 1 rfl d))) = (deg d : ZMod 2) := by
  rw [compactDegreeOfCartier, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  exact modTwoTopDegreeOfCartier_divisor C deg principal one parity two _ d

end DimensionGrowth.EtaleCompactSections
