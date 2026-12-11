/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedLissityWitness
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierPrincipalInverseGeometry

/-! Actual signed compact cohomology on a principal open of a family of
closed equations. Its mandatory original-coordinate labels use the unique
lift to the inverse-coordinate graph. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev principalEquationRing {R : Type} [CommRing R] {n : ℕ} (J : Ideal (Poly R n)) (D : Poly R n) :=
  inverseCoordinateRing (Ideal.Quotient.mk J D)

def principalEquationPoints {R K : Type} [CommRing R] [Field K] {n : ℕ} (J : Ideal (Poly R n)) (D : Poly R n)
    (b : R →+* K) : Set (Vec K n) :=
  {x | (∀ f ∈ J,eval₂ b x f = 0) ∧ eval₂ b x D ≠ 0}

/-- The evaluation is the unique extension of the original fibre coordinates
to the affine inverse graph. Its construction works for nonradical ideals. -/
def principalEquationEvaluation {R K : Type} [CommRing R] [Field K] {n : ℕ} (J : Ideal (Poly R n)) (D : Poly R n)
    (b : R →+* K) (x : principalEquationPoints J D b) : principalEquationRing J D →+* K :=
  let q := Ideal.Quotient.lift J (eval₂Hom b x.val) x.property.1
  IsLocalization.Away.lift (S:=principalEquationRing J D) (g:=q) (Ideal.Quotient.mk J D) (isUnit_iff_ne_zero.mpr x.property.2)

local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "π" n:arg R:arg J:arg D:arg =>
  Spec.algebraMap (Poly R n ⧸ J) (principalEquationRing J D) ≫ sp (Ideal.Quotient.mk J) ≫ Spec.algebraMap R (Poly R n)

/-- A geometric certificate for the compact image of a principal locally
closed fibre. The affine source is the inverse graph of the original
denominator, scheme-isomorphic over its base to the actual principal open.
The weight and phase can be any regular functions of that localized ring. -/
inductive PrincipalOpenSignedLissity {k : Type} [Field k] [Fintype k] {p n : ℕ}
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (A : Phase k p n) (i : ℕ) (U : Set (Vec (Alg k) p)) : Prop where
  | ofInverseGraph (odd : ringChar k ≠ 2) (Z : Scheme.{0}) (a : Z ⟶ Spec (.of (Poly (Alg k) p)))
      (immersion : IsImmersion a) (point : U → (Spec (.of (Alg k)) ⟶ Z))
      (coordinates : ∀ z : U,point z ≫ a = sp (eval z.val))
      (image : ∀ z : Vec (Alg k) p, ∀ v : Spec (.of (Alg k)) ⟶ Z,v ≫ a = sp (eval z) → z ∈ U)
      (R : Type) [CommRing R] [Algebra k R] (J : Ideal (Poly R n)) (D : Poly R n) [Nontrivial (principalEquationRing J D)]
      (r w : principalEquationRing J D) (unit : IsUnit w) (et : Algebra.Etale _ (KummerSign.Cover w))
      [IsSeparated (π n R J D)] [LocallyOfFinitePresentation (π n R J D)] [QuasiCompact (π n R J D)]
      (j : CompactificationOf (Over.mk (π n R J D))) (g : Z ⟶ Spec (.of R))
      (labels : ∀ z : U,∃ b : R →ₐ[k] Alg k, point z ≫ g = sp b.toRingHom ∧
        A.domain z.val = principalEquationPoints J D b.toRingHom ∧
        ∀ x : principalEquationPoints J D b.toRingHom,
          principalEquationEvaluation J D b.toRingHom x r = A.value z.val x.val ∧
            principalEquationEvaluation J D b.toRingHom x w = A.unit z.val x.val)
      (lisse : ∀ t : ℕ, IsFiniteTypeLocallyConstant (characterOrderLevel ι ψ (t+1)) Z.smallEtaleTopology
        ((etaleModuleInverseImage.{0,0} (characterOrderLevel ι ψ (t+1)) g).obj
          (PhasePair.relativeCompactCohomology (characterOrderLevel ι ψ (t+1)) (π n R J D) j
            (geometricSignedCoefficient ι ψ r w et t) i))) : PrincipalOpenSignedLissity ι ψ A i U

def withPrincipalOpenLissity (E : EtaleData) (ι : Coeff →+* ℂ) : EtaleData :=
  { E with lisse := fun A ψ i U ↦ PrincipalOpenSignedLissity ι ψ A i U ∨ E.lisse A ψ i U }

end DimensionGrowth.Fourier
