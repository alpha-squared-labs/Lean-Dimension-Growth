/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCoordinateConstituents
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineCharacter

/-! Affine-linear exponential constituents over finite subfields of the geometric
constants. The punctured curve, its labelled valuations and the coefficient
field of the original integral lattice are kept throughout. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory Module
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity ArtinSchreierTwist KloostermanPolynomialCover
attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {L : E.curveSystem k P} {Q : CurveReduction E L} (D : DescendedCurveCohomology Q)
variable {M : Type} [AddCommGroup M] [Module (IsLocalRing.ResidueField Q.R) M]
    [FiniteDimensional (IsLocalRing.ResidueField Q.R) M]
    (σ : Representation (IsLocalRing.ResidueField Q.R) (GeometricGroup (Alg k)) M)
local notation "F₀" => RatFunc (Alg k)
local notation "Ω" => GenericPoint (Alg k)

/-- The geometric generic action has phase aX+b for some nonzero slope
in a finite field of constants, arbitrary geometric intercept and nontrivial
character of that finite field. -/
def IsGeometricAffineCharacter {S V : Type} [Field S] [AddCommGroup V] [Module S V]
    (σ : Representation S (GeometricGroup (Alg k)) V) : Prop :=
  kloostermanInfinity (Alg k) ∈ P ∧
    ∃ (H : Type) (field : Field H), letI := field
    ∃ (fin : Fintype H) (alg : Algebra H (Alg k)), letI := fin; letI := alg
      ∃ (ψ : AddChar H S), ψ ≠ 1 ∧ ∃ (a : H), a ≠ 0 ∧ ∃ (b : Alg k) (v : GenericPoint (Alg k))
        (hv : v ^ Fintype.card H - v = algebraMap (F₀) (Ω)
          (algebraMap H (F₀) a * RatFunc.X + algebraMap (Alg k) (F₀) b)),
        Nonempty (σ.Equiv (characterLine (character ψ hv)))

omit [FiniteDimensional (IsLocalRing.ResidueField Q.R) M] in
theorem DescendedCurveCohomology.eulerPoincare_of_affineCharacter
    (A : GenericCurveLocalSystem (Alg k) D.u σ)
    (odd : ringChar k ≠ 2) (aff : IsGeometricAffineCharacter (P := P) σ) :
    let := Fintype.ofEquiv P D.boundary
    A.eulerPoincare (Q.O ∘ D.boundary.symm) := by
  let := Fintype.ofEquiv P D.boundary
  rcases aff with ⟨pole,H,field,fin,alg,ψ,nt,a,ha,b,v,hv,⟨e⟩⟩
  let := field
  let := fin
  let := alg
  have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  have oddH : ringChar H ≠ 2 := by
    rwa [Algebra.ringChar_eq H (Alg k), ← Algebra.ringChar_eq k (Alg k)]
  obtain ⟨t, ht⟩ := ArtinSchreierTwist.exists_root H (Alg k) b
  obtain ⟨u, hu⟩ := ArtinSchreierTwist.exists_root H (Ω) (algebraMap (F₀) (Ω) RatFunc.X)
  have c : (algebraMap (Alg k) (F₀) t) ^ Fintype.card H - algebraMap (Alg k) (F₀) t =
      algebraMap (Alg k) (F₀) b := by rw [← map_pow, ← map_sub, ht]
  have χ := character_affine_phase ψ a (algebraMap (Alg k) (F₀) t) c hu hv
  rw [χ] at e
  let B := puncturedCoordinateCharacterSystem (Alg k) P pole H (ψ.mulShift a) hu
  apply (A.eulerPoincare_equiv e B _).mpr
  apply puncturedCoordinateCharacter_eulerPoincare (Alg k) P pole H (ψ.mulShift a) hu
    (fun eq => nt ((ψ.mulShift_unit_eq_one_iff ha.isUnit).mp eq)) oddH B
  intro x
  simpa only [Function.comp_apply,D.boundary.symm_apply_apply] using D.above x

theorem DescendedCurveCohomology.finiteConductorWitness_of_affineCharacter
    (A : GenericCurveLocalSystem (Alg k) D.u σ) (simple : σ.IsIrreducible)
    (nt : ∃ g, σ g ≠ 1) (odd : ringChar k ≠ 2) (aff : IsGeometricAffineCharacter (P := P) σ) :
    D.finiteConductorWitness σ A :=
  D.finiteConductorWitness_of_eulerPoincare σ A simple nt odd (D.eulerPoincare_of_affineCharacter σ A odd aff)

/-- The integral comparison needs tests only for the constituents outside
the coordinate and the geometric affine-linear character families. -/
def IntegralCurveRemainingAffineConductorModels (E : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (P : Finset (Point (Alg k) 2)) (L : E.curveSystem k P),
    ringChar k ≠ 2 → ∃ (Q : CurveReduction E L) (D : DescendedCurveCohomology Q),
      ¬IsPGroup 2 (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ).asGroupHom.range →
      ∀ {M : Type} [AddCommGroup M] [Module (IsLocalRing.ResidueField Q.R) M]
        [FiniteDimensional (IsLocalRing.ResidueField Q.R) M]
        (σ : Representation (IsLocalRing.ResidueField Q.R) (GeometricGroup (Alg k)) M)
        (A : GenericCurveLocalSystem (Alg k) D.u σ),
        GenericSubquotient (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ) σ →
        σ.IsIrreducible → (∃ g, σ g ≠ 1) → ¬IsCoordinateCharacter (P := P) σ →
        ¬IsGeometricAffineCharacter (P := P) σ → D.finiteConductorWitness σ A

theorem descentModels_of_remainingAffineConductorModels (models : IntegralCurveRemainingAffineConductorModels E) :
    IntegralCurveDescentModels E := by
  apply descentModels_of_remainingConductorModels
  intro k _ _ P L odd
  obtain ⟨Q,D,test⟩ := models k P L odd
  refine ⟨Q,D,?_⟩
  intro wild M _ _ _ σ A occurs simple nt coord
  by_cases aff : IsGeometricAffineCharacter (P := P) σ
  · exact D.finiteConductorWitness_of_affineCharacter σ A simple nt odd aff
  · exact test wild σ A occurs simple nt coord aff

end DimensionGrowth.Fourier
