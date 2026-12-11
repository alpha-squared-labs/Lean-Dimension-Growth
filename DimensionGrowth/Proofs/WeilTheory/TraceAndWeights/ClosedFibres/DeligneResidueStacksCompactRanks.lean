/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneResidueCompactBaseChange
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneStacksSignedCutRanks

/-! Rank comparison after arithmetic descent of a whole coefficient tower.
The comparison retains the support cut at each finite level. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
open EtaleSiteComparison EtaleBaseChange EtaleCompactSections EtaleLinearHom BettiPhaseGraph
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k F Ω A B : Type} [Field k] [Fintype k] [Field F] [Field Ω] [Algebra F Ω]
    [CommRing A] [CommRing B] [IsNoetherian (Spec (.of B))]
    (f : Spec (.of A) ⟶ Spec (.of F)) (J : CompactificationOf (Over.mk f)) (h : A →+* B)
    (w : Spec (.of B) ⟶ fieldBaseChange (Over.mk J.toBase) Ω) [IsOpenImmersion w]
    (sq : IsPullback (Spec.map (CommRingCat.ofHom h)) w J.immersion (fieldBaseChangeProj (Over.mk J.toBase) Ω))
local notation "Λ" => Integral k
local notation "ιM" => ModuleCat.uliftFunctor.{1,0} (Λ)
local notation "lift" => sheafCompose (Spec (.of A)).smallEtaleTopology (ιM)
local notation "pull" => arithmeticPullback (Spec.map (CommRingCat.ofHom h)) (ModuleCat.{0} (Λ))
local notation "Hc" d:arg => compactSupportSheafCohomology (Λ) f J Ω (d : ℤ)
variable (D : ℕᵒᵖ ⥤ ModSheaf (Spec (.of A)) (Integral k)) (d : ℕ)

include sq in
def stacksDescendedCompactTower :
    (D ⋙ (lift)) ⋙ (Hc d) ≅ (D ⋙ (pull) ⋙ fourierCompactModuleFunctor w (Λ) d) ⋙ (ιM) := by
  let a := Functor.isoWhiskerLeft D (geometricCompactDerivedLinearIso (Λ) Ω f J d).symm
  let b := Functor.isoWhiskerRight (Functor.isoWhiskerLeft (D ⋙ extensionByZero J.immersion (Λ))
    (realizedArithmeticPullbackIso (fieldBaseChangeProj (Over.mk J.toBase) Ω) (Λ) d)) (ιM)
  let q := Functor.isoWhiskerLeft D (extensionByZeroArithmeticIso sq (Λ))
  exact a ≪≫ b ≪≫ Functor.isoWhiskerRight q (fourierModuleCohomologyFunctor _ (Λ) d ⋙ (ιM))

include sq in
theorem stacksDescendedCompactTower_finrank (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    Module.finrank Coeff ((stacksCharacterLimit ι ψ).obj ((D ⋙ (lift)) ⋙ (Hc d))) =
      Module.finrank Coeff ((ModuleCat.extendScalars (specialize k ι ψ)).obj
        (limit (D ⋙ (pull) ⋙ fourierCompactModuleFunctor w (Λ) d))) := by
  let T := D ⋙ (pull) ⋙ fourierCompactModuleFunctor w (Λ) d
  let v := lim.mapIso (stacksDescendedCompactTower f J h w sq D d) ≪≫ (preservesLimitIso (ιM) T).symm
  let ρ := ModuleCat.extendScalars.{0,0,1} (specialize k ι ψ)
  let := (specialize k ι ψ).toAlgebra
  let a := (ULift.moduleEquiv (R:=Λ) (M:=(limit T : ModuleCat.{0} (Λ)))).baseChange (Λ) Coeff _ _
  exact ((ρ.mapIso v).toLinearEquiv.finrank_eq).trans a.finrank_eq

end DimensionGrowth.Deligne
