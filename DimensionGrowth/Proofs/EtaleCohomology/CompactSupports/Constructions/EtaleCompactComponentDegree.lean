/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleKummerDegreeTrace
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactConstantCoefficients

/-! The normalized trace on a single component of the product cover follows
from the localization sequence at the geometric punctures and the Picard
and Brauer calculations on the complete curve. The finite group ring
uses one copy of the same trace in each additive coordinate. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EtaleCompactSections

abbrev constantModTwoModule (U : Scheme.{0}) :=
  (constantSheaf U.smallEtaleTopology (ModuleCat.{0} (ZMod 2))).obj (ModuleCat.of (ZMod 2) (ZMod 2))

abbrev constantModTwoAbelian (X : Scheme.{0}) :=
  (constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ZMod 2))

variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
variable {I : Type} [Finite I] (point : I → X.smallEtaleTopology.Point.{0}) (A : I → AddCommGrpCat.{0})
variable (inc : compactAbelianSheaf j (constantModTwoModule U) ⟶ constantModTwoAbelian X)
  (res : constantModTwoAbelian X ⟶ ∏ᶜ fun i ↦ (point i).skyscraperSheaf (A i))
  (zero : inc ≫ res = 0) (loc : (ShortComplex.mk inc res zero).ShortExact)
variable (two : IsUnit (2 : Γ(X,⊤))) (degree : Sheaf.H.{0} (etaleUnits X) 1 →+ ℤ)
  {P : Sheaf.H.{0} (etaleUnits X) 1} (one : degree P = 1) (divide : ∀ z, degree z = 0 → ∃ w, 2 • w = z)
  (brauer : ∀ b : Sheaf.H.{0} (etaleUnits X) 2, 2 • b = 0 → b = 0)

/-- The finite boundary contributes no positive cohomology. Thus the
complete-curve Kummer trace detects a compact class in degree two. -/
def compactComponentDegree : compactCohomology j (constantModTwoModule U) 2 ≃+ ZMod 2 :=
  (AddEquiv.ofBijective (Sheaf.H.map inc 2)
    (cohomology_bijective_of_punctureQuotient point A (S := ShortComplex.mk inc res zero)
      loc (Iso.refl _) 0)).trans (modTwoTopDegree X two degree one divide brauer)

open ArtinSchreierTwist.FiniteCoefficients

include loc two one divide brauer in
/-- Constant coefficients in the regular group ring at precision two, with
the same additive target as in the finite-cover transfer criterion. -/
def compactComponentGroupRingDegree (k : Type) [Field k] [Fintype k] :
    ↑((constantCompacts j (Level k 1) 2).obj (ModuleCat.of (Level k 1) (Level k 1))) ≃+ Level k 1 := by
  let scalar := compactComponentDegree j point A inc res zero loc two degree one divide brauer
  let group := ((MonoidAlgebra.coeffLinearEquiv (ZMod 2) (S := ZMod 2) (M := Multiplicative k)).trans
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Multiplicative k))).toAddEquiv
  exact (compactGroupRingCoordinates j k (ZMod 2) 2).addCommGroupIsoToAddEquiv.trans
    ((AddEquiv.piCongrRight (fun _ : Multiplicative k ↦ scalar)).trans group.symm)

end DimensionGrowth.EtaleCompactSections
