/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedChartCodimension
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioScalarPolynomialRanks

/-! Fourier support on the actual affine plane for a fixed geometric
polynomial and all geometric linear perturbations. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.RatioLeray
open EllipticArtinSchreier BettiPhaseGraph KummerSign CubicRatio
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
variable {k : Type} [Field k] [Fintype k]
local notation "K" => Alg k
local notation "S" => Poly (K) 2
local notation "coords" => (X : Fin 2 → S)
local notation "F" r:arg w:arg => r + (C ((w : Vec K 2) 0)*X 0 + C (w 1)*X 1 : S)
private def frequencyGraph (r : S) : Twists k 0 (2+1) 2 where
  domain _ := Set.range (fun a : (S) →ₐ[K] K ↦ a ∘ Fin.append (coords) ![r])
  phase := X (((0 : Fin 1).natAdd 2).natAdd 0)
  outputs i := X ((i.castAdd 1).natAdd 0)

omit [Fintype k] in
private theorem frequencyGraph_output (r : S) (z : Vec K 0) (y : Vec K (2+1)) :
    (frequencyGraph r).D z y = front y := by
  funext i
  simp only [Twists.D,frequencyGraph,geometric,map_X,eval_X,Fin.append_right,front]

omit [Fintype k] in
private theorem frequencyGraph_finite (r : S) : (frequencyGraph r).finiteFibres := by
  intro z w
  apply Set.Subsingleton.finite
  rintro _ ⟨⟨a,rfl⟩,ha⟩ _ ⟨⟨b,rfl⟩,hb⟩
  have eq := (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
  rw [frequencyGraph_output,frequencyGraph_output] at eq
  have ab : a=b := by
    ext i
    simpa [front] using congrFun eq i
  rw [ab]

omit [Fintype k] in
private theorem frequencyGraph_phase (r : S) (w : Vec K 2) :
    aeval (Fin.append (coords) ![r]) ((frequencyGraph r).phasePolynomial 0 w) = F r w := by
  simp only [Twists.phasePolynomial,frequencyGraph,geometric,map_X,aeval_X,Fin.append_right,Fin.append_left,
    map_add,map_mul,aeval_C,Matrix.cons_val_zero,Fin.sum_univ_two]
  rfl

/-- The nonzero public rank locus of any polynomial phase with two free
linear frequencies has codimension at least q−2. -/
theorem binaryPolynomial_frequencyCodimension (r : S) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
    (odd : ringChar k ≠ 2) (q : ℕ) (high : 2 ≤ q) :
    codimAtLeast {w : Vec K 2 | referenceEtale.rank (geometricPolynomialPhase Set.univ (F r w)) ψ 0 q ≠ 0}
      (q-2) := by
  classical
  choose L _ ranks using fun w : Vec K 2 ↦ binaryPolynomial_scalarRanks (F r w) odd ψ
  let et := (cover_finiteEtale (1:S) isUnit_one (by simpa only [map_ofNat] using
    (Deligne.geometricTwo_neZero odd).out.isUnit.map (algebraMap (K) (S)))).1
  let x := Fin.append (coords) ![r]
  have inj : Function.Injective (fun a : (S) →ₐ[K] K ↦ a ∘ x) := by
    intro a b h
    ext i
    simpa [x] using congrFun h (i.castAdd 1)
  have inside (a : (S) →ₐ[K] K) : a ∘ x ∈ (frequencyGraph r).domain 0 := ⟨a,rfl⟩
  have dim : topologicalKrullDim (Spec (.of (S))) ≤ (2 : ℕ) := by
    change topologicalKrullDim (PrimeSpectrum (S)) ≤ _
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field]
    simp
  simpa only [ranks,x,frequencyGraph_phase] using
    (frequencyGraph r).chartOutput_signedRankCodimension geometricCoefficientEmbedding ψ 0 x 1 et isUnit_one
      odd nt (frequencyGraph_finite r) inj inside L 2 q dim high

/-- Above the middle degree, some frequency has zero public rank. -/
theorem binaryPolynomial_exists_frequencyZero (r : S) (ψ : AddChar k ℂ) (nt : ψ ≠ 1)
    (odd : ringChar k ≠ 2) (q : ℕ) (high : 2 < q) :
    ∃ w : Vec K 2, referenceEtale.rank (geometricPolynomialPhase Set.univ (F r w)) ψ 0 q = 0 := by
  by_contra! all
  have whole : {w : Vec K 2 | referenceEtale.rank (geometricPolynomialPhase Set.univ (F r w)) ψ 0 q ≠ 0}
      = Set.univ := Set.eq_univ_of_forall all
  have c := binaryPolynomial_frequencyCodimension r ψ nt odd q high.le
  rw [whole] at c
  rcases c with empty | ⟨_,cap⟩
  · exact Set.univ_nonempty.ne_empty empty
  · rw [affineDim_univ] at cap
    have small : 2-(q-2) < 2 := by omega
    exact (not_le_of_gt (Nat.cast_lt.mpr small)) cap

end DimensionGrowth.RatioLeray
