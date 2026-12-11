/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioScalarPublicGraph
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioRankTruncation

/-! The original ratio graph over its spatial principal open, before
any change of coordinates or passage to the conic cover. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory BigOperators MvPolynomial
namespace DimensionGrowth.CubicRatio
open RatioLeray RegularTernaryCentre BettiPhaseGraph EtaleCompactSections
  EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients FourierConstructibleCurve
set_option autoImplicit false
set_option quotPrecheck false
variable {k : Type} [Field k] {m : ℕ}
local notation "K" => Alg k
local notation "last" => Fin.last m

def spatialRatioDenominator (k : Type) [Field k] (m : ℕ) : Poly k (m+1) :=
  X (Fin.last m) * (1-X (Fin.last m))

local notation "D" => spatialRatioDenominator (K) m
local notation "R" => Localization.Away (D)

def spatialRatioNumerator (P : Poly k m) (U : k) (w : Vec K (m+1)) : Poly K (m+1) :=
  C (algebraMap k (K) U) * rename (Fin.castAdd 1) (geometric P) +
    ((∑ i : Fin m, C (w (i.castAdd 1)) * X (i.castAdd 1)) - C (w (last)) * X (last)) * (D)

theorem spatialRatioDenominator_ne_zero : (D) ≠ 0 := by
  apply mul_ne_zero (X_ne_zero _)
  intro h
  have eq := congrArg (eval (fun _ : Fin (m+1) ↦ (0:K))) h
  simp at eq

/-- In particular for every ternary cubic and every geometric frequency,
all ranks of the original graph are the compact ranks on one common
compactification, with fraction numerator N and denominator ρ(1−ρ). -/
theorem spatialRatio_compactRanks [Fintype k] (P : Poly k m) (deg : P.totalDegree ≤ 3)
    (U : k) (w : Vec K (m+1)) (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ) :
    let := Localization.Away.isDomain (spatialRatioDenominator_ne_zero (k:=k) (m:=m))
    ∃ (J : TauCeti.Compactification (Spec.algebraMap (K) (R)))
      (et : Algebra.Etale (R) (KummerSign.Cover (1:R))), ∀ i,
      referenceEtale.rank (ratioPhase P U) ψ w i =
        compactTowerRank J.j
          (signedTower (k:=k) (chartFraction (D) (spatialRatioNumerator P U w)) 1 et)
          geometricCoefficientEmbedding ψ i := by
  let := Localization.Away.isDomain (spatialRatioDenominator_ne_zero (k:=k) (m:=m))
  have two : IsUnit (2:R) := by simpa only [map_ofNat] using
    (Deligne.geometricTwo_neZero odd).out.isUnit.map (algebraMap (K) (R))
  let e := (KummerSign.cover_finiteEtale (1:R) isUnit_one two).1
  have dom (x : Vec K (m+1)) : x ∈ (ratioPhase P U).domain w ↔ eval x (D) ≠ 0 := by
    simp only [spatialRatioDenominator,map_mul,map_sub,map_one,eval_X,mul_ne_zero_iff,sub_ne_zero]
    change _ ∧ _ ↔ _ ∧ _
    tauto
  have phase (x : Vec K (m+1)) (hx : x ∈ (ratioPhase P U).domain w) :
      eval x (D) * (ratioPhase P U).value w x = eval x (spatialRatioNumerator P U w) := by
    have nd := (dom x).mp hx
    simp only [spatialRatioNumerator,map_mul,map_add,map_sub,map_sum,eval_X,eval_C,eval_rename]
    change eval x (D) * (_ / (x (last)*(1-x (last))) + dot (front w) (front (n:=1) x) - _) = _
    have de : x (last)*(1-x (last)) = eval x (D) := by simp [spatialRatioDenominator]
    rw [de]
    change _ = algebraMap k (K) U * eval (front x) (geometric P) +
      (dot (front w) (front (n:=1) x)-_)*(eval x (D))
    field_simp [nd]
    <;> ring
  have unity (x : Vec K (m+1)) (_ : x ∈ (ratioPhase P U).domain w) : (ratioPhase P U).unit w x =
    eval x 1 := (map_one _).symm
  have unitEq : (algebraMap (Poly (K) (m+1)) (R)) 1 = (1:R) := map_one _
  have et : Algebra.Etale (R) (KummerSign.Cover (algebraMap (Poly (K) (m+1)) (R) 1)) :=
    unitEq.symm ▸ e
  obtain ⟨J,ranks⟩ := scalarPrincipal_publicRanks (D) (spatialRatioNumerator P U w) 1
    spatialRatioDenominator_ne_zero (ratioPhase P U) (phase_bounded P deg U)
      w dom phase unity et odd ψ
  exact ⟨J,e,fun i ↦ by convert ranks i using 1; congr 2; exact unitEq.symm⟩

end DimensionGrowth.CubicRatio
