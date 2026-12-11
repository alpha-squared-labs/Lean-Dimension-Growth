/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierSystem
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierAmbientPhase
import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierGeometricFactor

/-! The cohomological degree comparison in Katz, Lemma 13, for the original
finite coefficients and any number of affine equations. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory Polynomial
open Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- The closed scheme in the calculation is the simultaneous quotient by
the input equations, with the actual quotient map on every coefficient. -/
def multiplierZeroEquiv {L : Type} [CommRing L] (S : CommAlgCat.{0} L) (r : ℕ) (a : Fin r → S) :
    (S ⧸ Ideal.span (Set.range a)) ≃ₐ[L] multiplierZeroRing r S a :=
  (Ideal.quotientEquivAlgOfEq L (multiplierZeroMap_ker r S a).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (multiplierZeroMap_surjective r S a))

theorem multiplierZeroEquiv_mk {L : Type} [CommRing L] (S : CommAlgCat.{0} L) (r : ℕ) (a : Fin r → S) (x : S) :
    multiplierZeroEquiv S r a (Ideal.Quotient.mk _ x) = multiplierZeroMap r S a x := rfl

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] (n : ℕ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin L)).obj (cover L (Polynomial L) Polynomial.X))
    (j₀ : CompactificationOf (Over.mk (affineLineStructureMap L)))
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "Rₙ" => characterOrderLevel ι ψ n
local notation "ASₙ" => affineLineArtinSchreierSheaf L (Rₙ) (orderTraceCharacterLevel ι ψ L n) B o
local notation "Mod" A:arg => EtaleModules.{0,0} (Rₙ) (Spec (.of A))
local notation "pb" f:arg => etaleModuleInverseImage.{0,0} (Rₙ) f
local notation "spec" => multiplierSpec
local notation "H" j:arg => DerivedCategory.Plus.homologyFunctor _ j
local notation "topLine" => multiplierTopFactor ι ψ L n j₀
local notation "weight" p:arg G:arg b:arg => (pb p).obj G ⊗ (pb (multiplierConstantMap (F := L) b)).obj (ASₙ)
local notation "compact" p:arg j:arg M:arg => (derivedLowerShriek.{0,0} p j (Rₙ)).obj
  ((DerivedCategory.Plus.singleFunctor _ 0).obj M)

include odd nt in
/-- Degree `q+2r` on the full affine multiplier space equals degree `q`
on the simultaneous zero scheme with the residual phase and line factors.
For the structure morphism this is the compact cohomology comparison. -/
theorem multiplierSystem_cohomology (P S : CommAlgCat.{0} L) (v : P →ₐ[L] S)
    [LocallyOfFiniteType (spec v)] (r : ℕ) (a : Fin r → S) (b : S)
    (G : Mod P) (hG : IsLocallyFreeEtaleModule (Rₙ) G) (q : ℤ)
    (jX : CompactificationOf (Over.mk (spec ((multiplierGround S r).comp v))))
    (jZ : CompactificationOf (Over.mk (spec ((multiplierZeroMap r S a).comp v)))) :
    Nonempty ((H (q + 2*r)).obj (compact (spec ((multiplierGround S r).comp v)) jX
      (weight (spec ((multiplierGround S r).comp v)) G (multiplierLinearPhase r a b))) ≅
      (H q).obj (compact (spec ((multiplierZeroMap r S a).comp v)) jZ
        (weight (spec ((multiplierZeroMap r S a).comp v))
          (multiplierTopTwist ((pb (Spec.algebraMap L P)).obj (topLine)) r G) (multiplierZeroMap r S a b)))) := by
  obtain ⟨e⟩ := multiplierSystem_eliminate ι ψ L n B o j₀ odd nt P r S v a b G hG 0 jX jZ
  simp only [zero_add] at e
  exact ⟨(H (q + 2*r)).mapIso e ≪≫
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso
      (derivedLowerShriek.{0,0} _ jZ (Rₙ)) q (2*r)).app _⟩

def multiplierTopTwistIso {C : Type*} [Category* C] [MonoidalCategory C] {T : C}
    (e : T ≅ 𝟙_ C) (r : ℕ) (G : C) : multiplierTopTwist T r G ≅ G := by
  induction r generalizing G with
  | zero => exact Iso.refl _
  | succ r ih => exact ih (T ⊗ G) ≪≫ (e ⊗ᵢ Iso.refl G) ≪≫ λ_ G

end DimensionGrowth.BettiPhaseGraph
