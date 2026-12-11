/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeCharacterParameters
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationArtinSchreier
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiTraceCharacterComparison

/-! Over every extension of a fixed odd prime field, specialize one scalar
parameter in the prime-field phase to obtain the original finite-order
Artin--Schreier sheaf on the entire affine chart. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [Algebra (ZMod p) k]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
local notation "θₚ" => (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
local notation "q" n:arg => binaryOrderLevelCongr (characterOrder_eq_primeOrder (p:=p) ι ψ nt) n
local notation "χ" n:arg => ((q n).toMonoidHom.compAddChar (originalOrderCharacter ι ψ n))
local notation "θ" n:arg => originalOrderCharacter ι (θₚ) n

/-- The trace multiplier precedes the choices of affine base, phase and
positive precision. This is a sheaf isomorphism in the original integral
order modulo the corresponding power of two. -/
theorem originalSheaf_primeFieldParameter (odd : p ≠ 2) :
    ∃ a : kˣ, ∀ (A : Type) [CommRing A] [Nontrivial A] [Algebra k A] [Algebra (ZMod p) A]
      [IsScalarTower (ZMod p) k A] (r : A) (n : ℕ),
      let s := algebraMap k A (a:k) * r
      Nonempty (characterSheaf r (finiteEtale_fibre k A r).1 (χ n) ≅
        characterSheaf s (finiteEtale_fibre (ZMod p) A s).1 (θ n)) := by
  obtain ⟨h,nh,fac⟩ := originalOrder_primeTrace (p:=p) ι ψ nt
  let a := Units.mk0 h nh
  refine ⟨a,fun A _ _ _ _ _ r n ↦ ?_⟩
  let s := algebraMap k A (a:k) * r
  let T := (θ n).compAddMonoidHom (Algebra.trace (ZMod p) k).toAddMonoidHom
  have ch : χ n = T.mulShift (a:k) := DFunLike.ext _ _ fun v ↦ fac n v
  let ek := (finiteEtale_fibre k A s).1
  let ep := (finiteEtale_fibre (ZMod p) A s).1
  have oddp : ringChar (ZMod p) ≠ 2 := by rw [ringChar.eq (ZMod p) p]; exact odd
  have kernelUnit := (traceKernel_level_isUnit (k:=ZMod p) (L:=k) (n+1) oddp).map (orderLevelMap ι (θₚ) (n+1))
  have : IsIso (traceCharacterMorphism s ep ek (θ n) T (fun _ ↦ rfl)) :=
    traceCharacterMorphism_isIso s ep ek (θ n) T _ (by simpa only [map_natCast] using kernelUnit)
  exact ⟨eqToIso (congrArg (characterSheaf r (finiteEtale_fibre k A r).1) ch) ≪≫
    dilationCharacterSheafIso r s a rfl (finiteEtale_fibre k A r).1 ek T ≪≫
    asIso (traceCharacterMorphism s ep ek (θ n) T (fun _ ↦ rfl))⟩

end DimensionGrowth.Fourier
