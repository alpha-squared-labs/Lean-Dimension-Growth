/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierOpenCurveAdic
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveBranchCount
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierTopSupport

/-! The actual tower in any cohomological degree where the finite-level
groups decompose into one top-degree cyclic group per component. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k R : Type} [Field k] [Fintype k] [CommRing R] [Nontrivial R] [Algebra k R] (r : R)
  {V Y : Scheme.{0}} (w : V ⟶ Spec (.of R)) [IsOpenImmersion w] (j : V ⟶ Y) [IsOpenImmersion j]
  {J : Type} [Finite J] (d : ℕ)
local notation "et" => (finiteEtale_fibre k R r).1
local notation "F" n:arg => (arithmeticPullback w (ModuleCat.{0} (Level k n))).obj (levelSheaf r et n)

/-- Triviality of every deck scalar on the actual inverse limit follows from
the finite-level additive coordinates, without compatible choices of bases. -/
theorem fourierOpenAdic_fixed_of_product
    (degree : ∀ n, Nonempty (compactCohomology j (F n) d ≃+ (J → ZMod (2^n))))
    (large : 2^(Nat.card J) < ringChar k) (a : k)
    (x : ↑(limit (fourierOpenAdicDiagram (k := k) r w j d))) : universal k ℤ_[2] a • x = x := by
  let D := fourierOpenAdicDiagram (k := k) r w j d
  apply Concrete.limit_ext D
  intro t
  refine ((limit.π D t).hom.map_smul (universal k ℤ_[2] a) x).trans ?_
  let n := t.unop
  let z : moduleCohomology ((extensionByZero j (Level k n)).obj (F n)) d := limit.π D t x
  change modPow k n (universal k ℤ_[2] a) • z = z
  rw [show modPow k n (universal k ℤ_[2] a) = universal k (ZMod (2^n)) a from change_universal k _ a]
  let e : moduleCohomology ((extensionByZero j (Level k n)).obj (F n)) d ≃+ (J → ZMod (2^n)) := (degree n).some
  cases isEmpty_or_nonempty J with
  | inl empty => exact e.injective (Subsingleton.elim _ _)
  | inr inhabited =>
    let := Fintype.ofFinite J
    rw [Nat.card_eq_fintype_card] at large
    have lower : 2^1 ≤ 2^Fintype.card J := Nat.pow_le_pow_right (by decide) Fintype.card_pos
    exact twoPowerFamily_character_fixed e (universal k (ZMod (2^n))) (by omega) large a z

/-- Given the additive decomposition into chart groups and the individual
cyclic computations, every nontrivial character specialization vanishes. -/
theorem fourierOpenAdic_specialize_of_chartProduct
    (G : ℕ → J → Type) [∀ n t, AddCommGroup (G n t)]
    (product : ∀ n, Nonempty (compactCohomology j (F n) d ≃+ (∀ t, G n t)))
    (chart : ∀ t n, Nonempty (G n t ≃+ ZMod (2^n)))
    (large : 2^(Nat.card J) < ringChar k) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
      (limit (fourierOpenAdicDiagram (k := k) r w j d))) := by
  obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp nt
  have moved : specialize k ι ψ (universal k ℤ_[2] a) ≠ 1 := by
    rw [specialize_universal]
    intro eq
    exact ha (by simpa only [twoAdicLift_apply,map_one] using congrArg ι eq)
  apply extendScalars_zero_of_fixedScalar _ _ moved
  apply fourierOpenAdic_fixed_of_product (J := J) r w j d _ large a
  exact fun n ↦ ⟨(product n).some.trans (AddEquiv.piCongrRight fun t ↦ (chart t n).some)⟩

/-- The characteristic needed for the product calculation is uniform in the
residue field, the original equations, fibre, and component dimension. -/
theorem Twists.fourierTopComponentThreshold (b : ℕ) :
    ∃ N, ∀ (k : Type) [Field k], N < ringChar k → ∀ p n m (T : Twists k p n m),
      T.size b → ∀ z (e : ℕ), affineDim (T.domain z) = e →
      2^Nat.card {C | topComponent (T.domain z) C e} < ringChar k := by
  choose D count using FourierConstructibleCurve.minimalPrimeCount_bound b
  refine ⟨2^(∑ n ∈ Finset.range (b+1), D n),?_⟩
  intro k _ high p n m T size z e dim
  let S := T.domain z
  let I := vanishingIdeal (Alg k) S
  have : Finite I.minimalPrimes := (I.finite_minimalPrimes_of_isNoetherianRing _).to_subtype
  let f (C : {C | topComponent S C e}) : I.minimalPrimes :=
    ⟨vanishingIdeal (Alg k) C.val,topComponent_minimalPrime dim C.property⟩
  have inj : Function.Injective f := fun C E eq ↦ Subtype.ext (C.property.1.symm.trans
    ((congrArg (zeroLocus (Alg k)) (congrArg Subtype.val eq)).trans E.property.1))
  have cx := T.baseFibre_complexity size z
  have bound := (Nat.card_le_card_of_injective f inj).trans (count n (Alg k) S cx)
  exact (Nat.pow_le_pow_right (by decide) (bound.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le cx.1))))).trans_lt high

end DimensionGrowth
