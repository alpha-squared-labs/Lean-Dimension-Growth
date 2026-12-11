/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiTraceTowerTransition
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphWeightedTower

/-! Use the Artin–Schreier torsor of the finite field of definition with
the trace-extended characters at each dyadic precision. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DimensionGrowth.BettiPhaseGraph
open ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EtaleLinearHom EtaleCompactSections KummerSign
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] (L : Type) [Field L] [Fintype L] [Algebra k L]
    {A : Type} [CommRing A] [Nontrivial A] [Algebra k A] [Algebra L A] [IsScalarTower k L A] (r : A)
local notation "X" => Spec (.of A)
local notation "tr" => (Algebra.trace k L).toAddMonoidHom
local notation "θ" n:arg => universal k (ZMod (2^n))
local notation "χ" n:arg => (θ n).compAddMonoidHom (tr)
local notation "e₀" => (finiteEtale_fibre k A r).1
local notation "e₁" => (finiteEtale_fibre L A r).1
local notation "cmp" n:arg => traceCharacterMorphism r (e₀) (e₁) (θ n) (χ n) (fun _ ↦ rfl)

def traceCoordinateTower :=
  fourierIntegralCoefficientDiagram (fun n ↦ characterSheaf r (e₁) (χ n))
    (fun n ↦ changeCharacterSheaf (reduce k n.le_succ) r (e₁) (χ (n+1)) (χ n)
      (fun a ↦ change_universal k _ ((tr) a)))

@[no_expose] def traceCoordinateTowerIso (odd : ringChar k ≠ 2) :
    traceCoordinateTower (k := k) L r ≅ fourierIntegralLevelDiagram (k := k) r := by
  let f (a : ℕ) := (restrictCoeff (X) (modPow k a)).map (cmp a)
  have ht (a : ℕ) : IsIso (cmp a) := traceCharacterMorphism_isIso r (e₀) (e₁) _ _ _
    (traceKernel_level_isUnit (k := k) (L := L) a odd)
  let t := NatTrans.ofOpSequence (F := traceCoordinateTower (k := k) L r) (G := fourierIntegralLevelDiagram (k := k) r) f (by
    intro a
    have h := traceCharacter_changeCoefficients r (e₀) (e₁) (θ (a+1)) (χ (a+1)) (fun _ ↦ rfl)
      (θ a) (χ a) (fun _ ↦ rfl) (reduce k a.le_succ) (change_universal k _) (fun b ↦ change_universal k _ ((tr) b))
    simp only [traceCoordinateTower,fourierIntegralCoefficientDiagram,Functor.ofOpSequence_map_homOfLE_succ,
      fourierIntegralLevelDiagram_map_succ]
    apply Sheaf.hom_ext
    ext W x
    exact (ConcreteCategory.congr_hom (congrArg (fun u : characterSheaf r (e₁) (χ (a+1)) ⟶ _ ↦ u.hom.app W) h) x).symm)
  have (a : ℕᵒᵖ) : IsIso (t.app a) := inferInstanceAs (IsIso (f a.unop))
  have := NatIso.isIso_of_isIso_app t
  exact asIso t

@[no_expose] def traceSignedCoordinateTowerIso (u : A) (et : Algebra.Etale A (KummerSign.Cover u)) (odd : ringChar k ≠ 2) :
    traceCoordinateTower (k := k) L r ⋙ tensorCoefficientRight (signSheaf u et (Integral k)) ≅
      signedTower (k := k) r u et :=
  Functor.isoWhiskerRight (traceCoordinateTowerIso L r odd) (tensorCoefficientRight (signSheaf u et (Integral k)))

end DimensionGrowth.BettiPhaseGraph
