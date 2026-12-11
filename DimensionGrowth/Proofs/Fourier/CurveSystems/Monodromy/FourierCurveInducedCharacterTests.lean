/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierInducedSimpleCharacters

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

/-- It suffices to verify the geometric equation for coinduced nontrivial
character lines, allowing the finite character field to depend on the simple module. -/
def InducedCurveCharacterTests : Prop :=
  letI := Fintype.ofEquiv P D.boundary
  ∀ (H : Subgroup (Γ)), IsCyclic H → ¬ 2 ∣ Nat.card H →
    ∀ (S : Type) [Field S] [Finite S] [Algebra (κ) S] (χ : H →* Sˣ), χ ≠ 1 →
      ∀ L : GenericCurveLocalSystem (Alg k) D.u ((Representation.coind H.subtype (characterLine χ)).comp (res)),
        L.eulerPoincare (Q.O ∘ D.boundary.symm)

/-- A scalar character equation over its finite coefficient field implies the
vanishing of the induced class over the original field. -/
theorem CommonConductorCover.eulerDefect_of_coinducedCharacter
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker)
    (odd : ringChar k ≠ 2) (H : Subgroup (Γ)) (S : Type) [Field S] [Finite S] [Algebra (κ) S]
    (χ : H →* Sˣ)
    (test : letI := Fintype.ofEquiv P D.boundary
      ∀ L : GenericCurveLocalSystem (Alg k) D.u ((Representation.coind H.subtype (characterLine χ)).comp (res)),
        L.eulerPoincare (Q.O ∘ D.boundary.symm)) :
    C.eulerDefect D descends odd
      (residualClass (FDRep.of (residualRestrictScalars (κ) (Representation.coind H.subtype (characterLine χ))))) = 0 := by
  let := Fintype.ofEquiv P D.boundary
  let σ := Representation.coind H.subtype (characterLine χ)
  let A := FDRep.of (residualRestrictScalars (κ) σ)
  let B := FDRep.of σ
  have : CharP S 2 := charP_of_injective_algebraMap (algebraMap (κ) S).injective 2
  have op : IsOpen ((res).ker : Set (GeometricGroup (Alg k))) :=
    (isOpen_discrete ({1} : Set (Γ))).preimage (InfiniteGalois.restrictNormalHom_continuous C.N.toIntermediateField)
  let L := quotientResidualSystem D.u (res) descends op B
  let M := quotientResidualSystem D.u (res) descends op A
  apply (C.eulerDefect_eq_zero_iff D descends odd A M).mpr
  exact GenericCurveLocalSystem.eulerPoincare_restrictScalars (κ) L M _ (test L)

/-- Nonsplit simple modules over the original residual field require no
additional tests. Their induction is restriction of a coinduced scalar character. -/
theorem DescendedCurveCohomology.curveFormula_of_inducedCharacterTests
    (descends : (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤ (res).ker)
    (odd : ringChar k ≠ 2) (tests : InducedCurveCharacterTests D C) : CurveFormula E T := by
  apply D.curveFormula_of_inducedSimpleModules C descends odd
  intro H cyc hc
  apply inducedSimple_of_characterTests H cyc _ (C.eulerDefect_inducedUnit D descends odd H)
  intro S _ _ _ χ nt
  apply C.eulerDefect_of_coinducedCharacter D descends odd H S χ
  exact tests H cyc hc S χ nt

/-- Integral lattices and comparisons on the original open together with the
remaining induced character tests. The unramified finite quotient may depend on the curve. -/
def IntegralCurveInducedCharacterModels (E : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (P : Finset (Point (Alg k) 2)) (T : E.curveSystem k P),
    ringChar k ≠ 2 → ∃ (Q : CurveReduction E T) (D : DescendedCurveCohomology Q),
      ¬IsPGroup 2 (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ).asGroupHom.range →
        ∃ C : CommonConductorCover Q, (curveGenericMonodromy (Alg k) D.u).toMonoidHom.ker ≤
          (AlgEquiv.restrictNormalHom (F := RatFunc (Alg k)) (K₁ := GenericPoint (Alg k)) C.N).ker ∧
          InducedCurveCharacterTests D C

/-- The induced character tests yield integral descent models. -/
theorem descentModels_of_inducedCharacterModels (models : IntegralCurveInducedCharacterModels E) :
    IntegralCurveDescentModels E := by
  intro k _ _ P T odd
  obtain ⟨Q,D,h⟩ := models k P T odd
  refine ⟨Q,D,fun wild ↦ ?_⟩
  obtain ⟨C,descends,tests⟩ := h wild
  exact D.residueFormula_iff.mp (Q.residueFormula_iff_curveFormula.mpr
    (D.curveFormula_of_inducedCharacterTests C descends odd tests))

end DimensionGrowth.Fourier
