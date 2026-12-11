/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierCyclicScalarInduction
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Families.FourierCurveCoefficientExtension

/-! Reduction of the Grothendieck–Ogg–Shafarevich formula to nontrivial scalar characters of odd
cyclic subgroups over finite residual coefficient fields. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Module TauCeti
open scoped WithZero MonoidAlgebra Classical
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {R G : Type} [Field R] [Finite R] [Group G] [Finite G]

/-- A torsion-free target is unnecessary for this step. The scalar character of a
nonsplit simple module over a cyclic subgroup may use its own finite field. -/
theorem inducedSimple_of_characterTests {M : Type} [AddCommGroup M] (H : Subgroup G) (cyc : IsCyclic H)
    (f : ExactK0 (finiteModulesExactStructure R[G]) →+ M) (unit : f (indK0 R H 1) = 0)
    (tests : ∀ (S : Type) [Field S] [Finite S] [Algebra R S] (χ : H →* Sˣ), χ ≠ 1 →
      f (residualClass (FDRep.of (residualRestrictScalars R (Representation.coind H.subtype (characterLine χ))))) = 0)
    (A : FGModuleCat.{0} R[H]) (simple : IsSimpleModule R[H] A) :
    f (indK0 R H (ExactK0.of A)) = 0 := by
  classical
  let := cyc.commGroup
  let := Module.restrictScalars R (R[H]) A.obj
  have := IsScalarTower.restrictScalars R (R[H]) A.obj
  have : Module.Finite (R[H]) A.obj := A.property
  have : Module.Finite R A.obj := Module.Finite.trans (R[H]) A.obj
  let ρ := _root_.Representation.ofModule' (k := R) (G := H) A.obj
  have ir : ρ.IsIrreducible := (TauCeti.Representation.isIrreducible_ofModule'_iff A.obj).mpr simple
  have eq : ExactK0.of A = residualClass (FDRep.of ρ) := by
    let := Module.Finite.of_restrictScalars_finite R (R[H]) ρ.asModule
    exact (ExactK0.of_congr (TauCeti.Representation.ofModule'AsModuleEquiv A.obj).toFGModuleCatIso).symm
  rw [eq]
  obtain ⟨m⟩ := residualScalar_of_abelianFactor ρ (MonoidHom.id H) ρ rfl ir
  let := m.field
  let := m.finite
  let := m.algebra
  by_cases trivial : m.χ = 1
  · have same : residualRestrictScalars R (characterLine m.χ) = Representation.trivial R H m.S := by
      ext g x
      change (m.χ g : m.S) * x = x
      simp [trivial]
    have e := m.identifies
    rw [same] at e
    rw [residualClass_of_equiv (FDRep.of ρ) (FDRep.of (Representation.trivial R H m.S)) e,
      residualClass_trivial, ← nsmul_one, map_nsmul, map_nsmul, unit, nsmul_zero]
  · have v := @tests m.S m.field m.finite m.algebra m.χ trivial
    exact (congrArg f (inducedClass_of_restrictedCharacter H ρ m.χ m.identifies)).trans v
end DimensionGrowth.Fourier
