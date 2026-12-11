/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalCharacterConductor
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeToConductorAssembly

/-! The remaining GOS input on the original integral models can use explicit
pole orders at all rational Artin–Schreier constituents. -/
public noncomputable section
open AlgebraicGeometry Module
namespace DimensionGrowth.Fourier
open ArtinSchreierTwist ArtinSchreierInfinity EllipticArtinSchreier FixedSquareEllipticOpen
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite

variable {k S M : Type} [Field k] [Fintype k] [Field S] [AddCommGroup M] [Module S M]
local instance : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
local instance : Algebra (ZMod (ringChar k)) k := ZMod.algebra _ _
/-- An original residual representation presented by a rational phase, together
with the trace character on the prime field which computes its local Swan terms. -/
structure RationalResidualPresentation (σ : Representation S (GeometricGroup (Alg k)) M) where
  additive : AddChar k S
  primeCharacter : AddChar (ZMod (ringChar k)) S
  nontrivial : primeCharacter ≠ 1
  multiplier : k
  factors : ∀ a : k, additive a = primeCharacter (Algebra.trace (ZMod (ringChar k)) k (multiplier*a))
  phase : RatFunc (Alg k)
  root : GenericPoint (Alg k)
  equation : root^Fintype.card k-root = algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k)) phase
  identifies : σ.Equiv (characterLine (character additive equation))

/-- Every nontrivial finite-field additive character has such a prime-field
trace presentation without any extra choice of character data in the input. -/
theorem rationalResidualPresentation_of_character {σ : Representation S (GeometricGroup (Alg k)) M}
    (ψ : AddChar k S) (nt : ψ ≠ 1) {f : RatFunc (Alg k)} {z : GenericPoint (Alg k)}
    (root : z^Fintype.card k-z = algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k)) f)
    (e : σ.Equiv (characterLine (character ψ root))) : Nonempty (RationalResidualPresentation σ) := by
  obtain ⟨θ,h,nθ,_,factor⟩ := finiteField_trace_factor (p:=ringChar k) ψ nt
  exact ⟨⟨ψ,θ,nθ,h,factor,f,z,root,e⟩⟩

variable {E : EtaleData} {P : Finset (Point (Alg k) 2)} {L : E.curveSystem k P} {Q : CurveReduction E L}
    (C : CommonConductorCover Q) (D : DescendedCurveCohomology Q)
local notation "κ" => IsLocalRing.ResidueField Q.R
variable {W : Type} [AddCommGroup W] [Module (IsLocalRing.ResidueField Q.R) W] {σ : Representation (IsLocalRing.ResidueField Q.R) (GeometricGroup (Alg k)) W}
    (A : GenericCurveLocalSystem (Alg k) D.u σ) (sub : GenericSubquotient (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ) σ)

/-- For each rational presentation test only the actual first compact rank
against reduced pole orders. All other residual systems retain the existing test. -/
def CommonConductorCover.poleRankTests : Prop :=
  (∀ v : RationalResidualPresentation σ,
    (finrank (κ) ((fourierCompactModuleFunctor D.u (κ) 1).obj A.F) : ℝ) =
      (P.card:ℝ)-2 + ∑ x : P, (reducedPoleOrder (parameterPlace x.val) (ringChar k)
        (algebraMap k (RatFunc (Alg k)) v.multiplier * v.phase) : ℝ)) ∧
    (IsEmpty (RationalResidualPresentation σ) → C.lowerRank D A sub)

theorem CommonConductorCover.lowerRank_iff_poleRankTests :
    C.lowerRank D A sub ↔ C.poleRankTests D A sub := by
  constructor
  · intro hr
    refine ⟨fun v ↦ ?_,fun _ ↦ hr⟩
    exact (C.lowerRank_rationalCharacter_iff D sub v.additive v.primeCharacter v.nontrivial
      v.multiplier v.factors v.equation v.identifies A).mp hr
  · intro test
    cases isEmpty_or_nonempty (RationalResidualPresentation σ) with
    | inl empty => exact test.2 empty
    | inr present =>
      obtain ⟨v⟩ := present
      exact (C.lowerRank_rationalCharacter_iff D sub v.additive v.primeCharacter v.nontrivial
        v.multiplier v.factors v.equation v.identifies A).mpr (test.1 v)

end DimensionGrowth.Fourier
