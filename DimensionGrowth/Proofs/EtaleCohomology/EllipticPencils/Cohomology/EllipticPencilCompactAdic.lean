/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilTwistedDualTower
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleCohomologyScalars
public import Mathlib.Algebra.Category.ModuleCat.Limits

/-! Cohomology of the twisted dual with its coefficient action.
First take the inverse limit of compact cohomology at finite precision,
then extend the integral group ring along the specified character. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier

variable (k : Type) [Field k] [Fintype k] {K : Type} [Field K] [Algebra k K]
  [NeZero (2:K)] [NeZero (3:K)] (m d e : K)
  (C : TauCeti.Compactification (parameterStructure (fixedSquareDiscriminant m d e)))
local notation "D" j => torsionTwistedDual m d e j k
abbrev compactLevelModule (n degree : ℕ) :=
  moduleCohomology ((extensionByZero C.j (Level k n)).obj (D n)) degree
abbrev compactIntegralLevel (n degree : ℕ) :=
  (ModuleCat.restrictScalars.{0} (modPow k n)).obj (compactLevelModule k m d e C n degree)

/-- The same compactly supported cohomology morphism in the category
of modules over the integral character group ring. -/
def compactIntegralStep (n degree : ℕ) :
    compactIntegralLevel k m d e C (n+1) degree ⟶ compactIntegralLevel k m d e C n degree := by
  let h := reduce k n.le_succ
  let φ := extendCoefficientMap C.j h (torsionTwistedDualReduction k m d e n)
  let q := moduleCohomologyMap h φ degree
  exact ModuleCat.ofHom (X := compactIntegralLevel k m d e C (n+1) degree)
    (Y := compactIntegralLevel k m d e C n degree) {
    toFun := fun x ↦ q x
    map_add' := q.map_add
    map_smul' := fun a x ↦ (q.map_smulₛₗ (modPow k (n+1) a) x).trans
      (congrArg (fun r : Level k n ↦ r • q x) (DFunLike.congr_fun (reduce_comp_modPow k n.le_succ) a)) }

theorem compactIntegralStep_apply (n degree : ℕ) (x : compactIntegralLevel k m d e C (n+1) degree) :
    compactIntegralStep k m d e C n degree x =
      Sheaf.H.map (compactAbelianMap C.j (reduce k n.le_succ) (torsionTwistedDualReduction k m d e n))
        degree x := rfl

def compactIntegralDiagram (degree : ℕ) : ℕᵒᵖ ⥤ ModuleCat.{0} (Integral k) :=
  Functor.ofOpSequence (X := fun n ↦ compactIntegralLevel k m d e C n degree)
    fun n ↦ compactIntegralStep k m d e C n degree

abbrev integralCompactCohomology (degree : ℕ) := limit (compactIntegralDiagram k m d e C degree)

def specializedCompactCohomology (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (degree : ℕ) : ModuleCat.{0} Coeff :=
  (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (integralCompactCohomology k m d e C degree)

theorem integralCompactCohomology_zero : IsZero (integralCompactCohomology k m d e C 0) := by
  apply (limit.isLimit _).isZero_pt
  apply (compactIntegralDiagram k m d e C 0).isZero_iff.mpr
  intro j
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact compactDegreeZero m d e C (D j.unop) (torsionTwistedDual_rankTwo m d e j.unop k)

theorem specializedCompactCohomology_zero (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    IsZero (specializedCompactCohomology k m d e C ι ψ 0) :=
  (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).map_isZero (integralCompactCohomology_zero k m d e C)

end DimensionGrowth.FixedSquareEllipticOpen
