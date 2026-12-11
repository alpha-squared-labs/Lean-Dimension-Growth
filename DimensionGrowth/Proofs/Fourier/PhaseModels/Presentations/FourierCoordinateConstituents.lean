/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPuncturedGenericCharacter
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveFiniteConductor
import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteSwan

/-! The actual degree-one conductor computation for coordinate Artin–Schreier
constituents of an integral lattice on its original punctured curve. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory Module MeasureTheory
open scoped WithZero
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity ArtinSchreierTwist KloostermanPolynomialCover
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
section Transport
variable {K S : Type} [Field K] [Field S] [Finite S] [CharP S 2] {U : Scheme.{0}}
    [IrreducibleSpace U] {j : U ⟶ binaryProjectiveLine K} [IsOpenImmersion j]
    {V W : Type} [AddCommGroup V] [Module S V] [AddCommGroup W] [Module S W]
    {ρ : Representation S (GeometricGroup K) V} {τ : Representation S (GeometricGroup K) W}

/-- Keep the sheaf on the same open and change the coordinates of its generic fibre. -/
@[expose] def GenericCurveLocalSystem.changeRepresentation (A : GenericCurveLocalSystem K j ρ)
    (e : ρ.Equiv τ) : GenericCurveLocalSystem K j τ where
  F := A.F
  lisse := A.lisse
  linearFibre := e.symm.toLinearEquiv.trans A.linearFibre
  linearEquivariant g v := by
    change A.linearFibre (e.symm (τ g v)) = _
    have h : e.symm (τ g v) = ρ g (e.symm v) :=
      Representation.IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap g v
    exact (congrArg A.linearFibre h).trans (A.linearEquivariant g (e.symm v))

omit [Finite S] [CharP S 2] in
theorem coefficientSwan_equiv {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    {σ : Representation S (Gal(Ω/F)) V} {σ' : Representation S (Gal(Ω/F)) W}
    (O : ValuationSubring Ω) (e : σ.Equiv σ') : coefficientSwan O σ = coefficientSwan O σ' := by
  have cod (I : Subgroup (Gal(Ω/F))) : inertiaFixedCodim σ I = inertiaFixedCodim σ' I := by
    simpa only [Subgroup.map_id] using inertiaFixedCodim_quotient σ' (MonoidHom.id _) e I
  unfold coefficientSwan
  simp only [cod]

omit [CharP S 2] in
theorem GenericCurveLocalSystem.eulerPoincare_equiv (A : GenericCurveLocalSystem K j ρ)
    (e : ρ.Equiv τ) (B : GenericCurveLocalSystem K j τ) [Fintype (punctures K j)]
    (O : punctures K j → ValuationSubring (GenericPoint K)) : A.eulerPoincare O ↔ B.eulerPoincare O := by
  have eq : A.compactEuler = B.compactEuler := (A.changeRepresentation e).compactEuler_eq B
  unfold GenericCurveLocalSystem.eulerPoincare
  simp only [eq,e.toLinearEquiv.finrank_eq,fun x ↦ coefficientSwan_equiv (O x) e]

end Transport

section Curve
attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {L : E.curveSystem k P} {Q : CurveReduction E L} (D : DescendedCurveCohomology Q)
local notation "κ" => IsLocalRing.ResidueField Q.R
local notation "F₀" => RatFunc (Alg k)
local notation "Ω" => GenericPoint (Alg k)
local notation "Fields" => FiniteGaloisIntermediateField (F₀) (Ω)

variable {M : Type} [AddCommGroup M] [Module (IsLocalRing.ResidueField Q.R) M] [FiniteDimensional (IsLocalRing.ResidueField Q.R) M]
  (σ : Representation (IsLocalRing.ResidueField Q.R) (GeometricGroup (Alg k)) M)

/-- The puncturing contains infinity and this constituent is linearly equivalent
to the coordinate character of a nontrivial finite-field additive character. -/
def IsCoordinateCharacter {S V : Type} [Field S] [AddCommGroup V] [Module S V]
    (σ : Representation S (GeometricGroup (Alg k)) V) : Prop :=
  kloostermanInfinity (Alg k) ∈ P ∧
    ∃ (ψ : AddChar k S), ψ ≠ 1 ∧ ∃ (z : Ω)
      (root : z ^ Fintype.card k - z = algebraMap (F₀) (Ω) RatFunc.X),
      Nonempty (σ.Equiv (characterLine (character ψ root)))

omit [FiniteDimensional (IsLocalRing.ResidueField Q.R) M] in
theorem DescendedCurveCohomology.eulerPoincare_of_coordinate (A : GenericCurveLocalSystem (Alg k) D.u σ)
    (odd : ringChar k ≠ 2) (coord : IsCoordinateCharacter (P := P) σ) :
    letI := Fintype.ofEquiv P D.boundary
    A.eulerPoincare (Q.O ∘ D.boundary.symm) := by
  let := Fintype.ofEquiv P D.boundary
  have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  rcases coord with ⟨pole,ψ,nt,z,root,⟨e⟩⟩
  let B := puncturedCoordinateCharacterSystem (Alg k) P pole k ψ root
  apply (A.eulerPoincare_equiv e B _).mpr
  apply puncturedCoordinateCharacter_eulerPoincare (Alg k) P pole k ψ root nt odd B
  intro x
  simpa only [Function.comp_apply,D.boundary.symm_apply_apply] using D.above x

/-- A finite Galois quotient, normalized valuations and compact rank identity for
one residual constituent at all of the original punctures. -/
def DescendedCurveCohomology.finiteConductorWitness (A : GenericCurveLocalSystem (Alg k) D.u σ) : Prop :=
  let := Fintype.ofEquiv P D.boundary
  ∃ (N : Fields) (τ : Representation (κ) (Gal(N/(F₀))) M) (w : P → Valuation N ℤᵐ⁰),
    τ.comp (AlgEquiv.restrictNormalHom N) = σ ∧
    (∀ x, (Q.O x).comap (algebraMap N (Ω)) = (w x).valuationSubring) ∧
    (finrank (κ) ((fourierCompactModuleFunctor D.u (κ) 1).obj A.F) : ℝ) =
      (finrank (κ) M : ℝ) * (Nat.card (punctures (Alg k) D.u) - 2) +
        ∑ x, (quotientUpperSwan (F₀) (w (D.boundary.symm x)) τ).toReal

/-- For a nontrivial simple constituent, the absolute Euler identity descends
to a finite Galois quotient with normalized valuations over all named points. -/
theorem DescendedCurveCohomology.finiteConductorWitness_of_eulerPoincare
    (A : GenericCurveLocalSystem (Alg k) D.u σ) (simple : σ.IsIrreducible)
    (nt : ∃ g, σ g ≠ 1) (odd : ringChar k ≠ 2) (euler : letI := Fintype.ofEquiv P D.boundary
      A.eulerPoincare (Q.O ∘ D.boundary.symm)) :
    D.finiteConductorWitness σ A := by
  let := Fintype.ofEquiv P D.boundary
  have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  have : Finite M := Module.finite_of_finite (κ)
  have hcont := ((genericCurveLocalSystem_iff _ _ σ).mp ⟨A⟩).2
  obtain ⟨N,τ,w,factor,places⟩ := finiteLevelConductors σ hcont Q.O (fun x ↦ FixedSquareEllipticOpen.parameterPlace x.val)
    (fun x ↦ FixedSquareEllipticOpen.parameterPlace_surjective x.val) D.above (fun x ↦ coordinatePlaceResidue_closed x.val)
  have := A.compactTwo_of_irreducible simple nt
  have rank := (A.eulerPoincare_iff_firstRank nt _).mp euler
  refine ⟨N,τ,w,factor,fun x ↦ (places x).2.1,?_⟩
  simpa only [Function.comp_apply,fun x ↦ (places x).2.2,
    Module.finrank_zero_of_subsingleton (M := (fourierCompactModuleFunctor D.u (κ) 2).obj A.F),
    Nat.cast_zero,zero_add] using rank

theorem DescendedCurveCohomology.finiteConductorWitness_of_coordinate
    (A : GenericCurveLocalSystem (Alg k) D.u σ) (simple : σ.IsIrreducible)
    (nt : ∃ g, σ g ≠ 1) (odd : ringChar k ≠ 2) (coord : IsCoordinateCharacter (P := P) σ) :
    D.finiteConductorWitness σ A :=
  D.finiteConductorWitness_of_eulerPoincare σ A simple nt odd (D.eulerPoincare_of_coordinate σ A odd coord)

/-- After integral descent, only the nontrivial simple factors outside the
coordinate Artin–Schreier case require a finite conductor computation. -/
@[expose] def IntegralCurveRemainingConductorModels (E : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (P : Finset (Point (Alg k) 2)) (L : E.curveSystem k P),
    ringChar k ≠ 2 → ∃ (Q : CurveReduction E L) (D : DescendedCurveCohomology Q),
      ¬IsPGroup 2 (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ).asGroupHom.range →
      ∀ {M : Type} [AddCommGroup M] [Module (IsLocalRing.ResidueField Q.R) M]
        [FiniteDimensional (IsLocalRing.ResidueField Q.R) M]
        (σ : Representation (IsLocalRing.ResidueField Q.R) (GeometricGroup (Alg k)) M)
        (A : GenericCurveLocalSystem (Alg k) D.u σ),
        GenericSubquotient (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ) σ →
        σ.IsIrreducible → (∃ g, σ g ≠ 1) → ¬IsCoordinateCharacter (P := P) σ → D.finiteConductorWitness σ A

theorem descentModels_of_remainingConductorModels (models : IntegralCurveRemainingConductorModels E) :
    IntegralCurveDescentModels E := by
  apply descentModels_of_finiteConductorModels
  intro k _ _ P L odd
  obtain ⟨Q,D,test⟩ := models k P L odd
  refine ⟨Q,D,?_⟩
  intro wild M _ _ _ σ A occurs simple nt
  by_cases coord : IsCoordinateCharacter (P := P) σ
  · exact D.finiteConductorWitness_of_coordinate σ A simple nt odd coord
  · exact test wild σ A occurs simple nt coord

end Curve
end DimensionGrowth.Fourier
