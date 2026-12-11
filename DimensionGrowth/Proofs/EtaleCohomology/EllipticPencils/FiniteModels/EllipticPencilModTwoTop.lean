/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilFiniteTopDuality
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleCohomologyFixedScalars

/-! Reduction of the positive-characteristic duality input to the
mod-two level, given the short exact coefficient sequences on the
chosen compactification. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Opposite
open scoped Classical
namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients EtaleCompactSections
variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
  [NeZero (2:K)] [NeZero (3:K)] (m d e : K)
  (C : TauCeti.Compactification (parameterStructure (fixedSquareDiscriminant m d e)))
local notation "Λ" => Integral k
local notation "J" => C.Xbar.smallEtaleTopology

/-- All levels, extended by zero and then viewed as module sheaves over
the common integral group ring. -/
abbrev compactIntegralSheaf (n : ℕ) :=
  (sheafCompose J (ModuleCat.restrictScalars.{0} (modPow k n))).obj
    ((extensionByZero C.j (Level k n)).obj (torsionTwistedDual m d e n k))

local notation "F" n => compactIntegralSheaf (k := k) m d e C n
set_option quotPrecheck false in
local notation "U" => sheafCompose J (forget₂ (ModuleCat.{0} Λ) AddCommGrpCat.{0})

/-- Each higher finite precision is an extension of the preceding
coefficient sheaf by the mod-two sheaf. Only this coefficient-level
input is needed for the long exact sequence. -/
def CompactModTwoFiltration : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ (i : (F 1) ⟶ (F (n+1))) (r : (F (n+1)) ⟶ (F n)) (zero : i ≫ r = 0),
    ((ShortComplex.mk i r zero).map (U)).ShortExact

variable (f : FixedSquareEllipticOpen.Ring m d e →+* RatFunc K)
  (over : f.comp (algebraMap K[X] (FixedSquareEllipticOpen.Ring m d e)) =
    eval₂RingHom (algebraMap K (RatFunc K)) RatFunc.X)
  {z : GenericPoint K} (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) RatFunc.X)
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
  {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

include over root in
/-- Separation of top compact classes by actual evaluations at precision
two (coefficients modulo 2), together with coefficient exactness, forces
the top character specialization to vanish at characteristic zero. -/
theorem compactSecond_zero_of_modTwoDetection (large : 3 < p) (nt : ψ ≠ 1)
    (detection : TopDualDetectionAt (k := k) m d e C 1)
    (filtration : CompactModTwoFiltration (k := k) m d e C) :
    IsZero (specializedCompactCohomology k m d e C ι ψ 2) := by
  obtain ⟨u,hu,order,inv⟩ := levelGlobalDualForms_translation m d e f over root ι ψ large nt
  have cop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two Fact.out).mpr (by omega)
  have unit₂ : IsUnit (p : ℤ_[2]) := PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr cop)
  have unit : IsUnit (p : Λ) := by simpa only [map_natCast] using unit₂.map (algebraMap ℤ_[2] Λ)
  have base := compactTop_fixedScalar_at m d e C 1 (inv 1) detection
  have levels (n : ℕ) : ∀ x : moduleCohomology (F (n+1)) 2, u • x = x := by
    induction n with
    | zero => exact base
    | succ n ih =>
      obtain ⟨i,r,zero,short⟩ := filtration (n+1) (by omega)
      exact cohomology_fixedScalar_of_shortExact (ShortComplex.mk i r zero) short 2 order unit base ih
  have allLevels (n : ℕ) (y : compactIntegralLevel k m d e C n 2) : u • y = y := by
    cases n with
    | zero =>
      let t : compactLevelModule k m d e C 0 2 := y
      have e₀ : modPow k 0 u = 1 := MonoidAlgebra.coeff_injective (Finsupp.ext fun _ ↦
        @Subsingleton.elim (ZMod 1) _ _ _)
      exact (congrArg (fun a : Level k 0 ↦ a • t) e₀).trans (one_smul _ t)
    | succ n => exact levels n y
  apply extendScalars_zero_of_fixedScalar (specialize k ι ψ) _ hu
  let V := compactIntegralDiagram k m d e C 2
  intro x
  apply Concrete.limit_ext V
  intro j
  exact ((limit.π V j).hom.map_smul u x).trans (allLevels j.unop _)

end DimensionGrowth.FixedSquareEllipticOpen
