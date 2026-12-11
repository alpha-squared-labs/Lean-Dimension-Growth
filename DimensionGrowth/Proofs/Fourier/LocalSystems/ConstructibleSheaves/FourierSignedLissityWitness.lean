/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderFiniteLevels
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedOrderLocalLine
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleStacksExtensionByZero
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientSquare
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPhaseRelativeKunneth
public import DimensionGrowth.FiniteField

/-! A certificate for lissity on an immersed parameter scheme, before a
shared étale realization is chosen. The affine equations and their two
functions specialize to the original phase in its original coordinates.
The compact coefficient uses its actual character order at every level. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory MvPolynomial Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients BettiPhaseGraph
attribute [local instance] Sheaf.monoidalCategory HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Λ" t:arg => characterOrderLevel ι ψ ((t:ℕ)+1)

/-- The Artin–Schreier character specified by ψ tensored with the sign
line specified by the original unit, over its own integral order quotient. -/
def geometricSignedCoefficient {A : Type} [CommRing A] [Nontrivial A] [Algebra k A] (r w : A)
    (et : Algebra.Etale A (KummerSign.Cover w)) (t : ℕ) : EtaleModules.{0,0} (Λ t) (Spec (.of A)) :=
  let X := Spec (.of A)
  let χ := (orderLevelMap ι ψ (t+1)).toMonoidHom.compAddChar (universal k (ZMod (2^(t+1))))
  let q := (orderLevelMap ι ψ (t+1)).comp (modPow k (t+1))
  (sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ t))).obj
    ((characterSheaf r (finiteEtale_fibre k A r).1 χ) ⊗ (EtaleLinearHom.extendCoeff X q).obj (KummerSign.signSheaf w et (Integral k)))

local notation "sp" h:arg => Spec.map (CommRingCat.ofHom h)
local notation "π" n:arg R:arg J:arg => sp (Ideal.Quotient.mk J) ≫ Spec.algebraMap R (Poly R n)
local notation "cl" J:arg F:arg => Ideal.Quotient.mk J F

/-- Every finite-level cohomology sheaf in the indicated degree is lisse
on an immersion with precisely the specified parameter points. The source,
additive function and quadratic weight are given by equations over one
coefficient ring, with simultaneous specialization on the entire stratum. -/
inductive SignedCompactLissity {p n : ℕ} (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (A : Phase k p n) (i : ℕ) (U : Set (Vec (Alg k) p)) : Prop where
  | ofEquations (odd : ringChar k ≠ 2) (Z : Scheme.{0}) (a : Z ⟶ Spec (.of (Poly (Alg k) p)))
      (immersion : IsImmersion a) (point : U → (Spec (.of (Alg k)) ⟶ Z))
      (coordinates : ∀ z : U, point z ≫ a = sp (eval z.val))
      (image : ∀ z : Vec (Alg k) p, ∀ v : Spec (.of (Alg k)) ⟶ Z, v ≫ a = sp (eval z) → z ∈ U)
      (R : Type) [CommRing R] [Algebra k R] (J : Ideal (Poly R n)) [Nontrivial (Poly R n ⧸ J)]
      (F H : Poly R n) (unit : IsUnit (cl J H)) (et : Algebra.Etale (Poly R n ⧸ J) (KummerSign.Cover (cl J H)))
      [IsSeparated (π n R J)] [LocallyOfFinitePresentation (π n R J)] [QuasiCompact (π n R J)]
      (j : CompactificationOf (Over.mk (π n R J))) (g : Z ⟶ Spec (.of R))
      (labels : ∀ z : U, ∃ b : R →ₐ[k] Alg k, point z ≫ g = sp b.toRingHom ∧
        A.domain z.val = zeroLocus (Alg k) (J.map (MvPolynomial.map (σ:=Fin n) b.toRingHom)) ∧
        ∀ x ∈ A.domain z.val, eval x (MvPolynomial.map b.toRingHom F) = A.value z.val x ∧
          eval x (MvPolynomial.map b.toRingHom H) = A.unit z.val x)
      (lisse : ∀ t : ℕ, IsFiniteTypeLocallyConstant (characterOrderLevel ι ψ (t+1)) Z.smallEtaleTopology
        ((etaleModuleInverseImage.{0,0} (characterOrderLevel ι ψ (t+1)) g).obj
          (PhasePair.relativeCompactCohomology (characterOrderLevel ι ψ (t+1)) (π n R J) j (geometricSignedCoefficient ι ψ (cl J F) (cl J H) et t) i))) :
      SignedCompactLissity ι ψ A i U

/-- Enlarge the old lissity predicate precisely by the closed equation
families carrying a geometric compact-cohomology certificate. -/
def withSignedCompactLissity (E : EtaleData) (ι : Coeff →+* ℂ) : EtaleData :=
  { E with lisse := fun A ψ i U ↦ SignedCompactLissity ι ψ A i U ∨ E.lisse A ψ i U }

end DimensionGrowth.Fourier
