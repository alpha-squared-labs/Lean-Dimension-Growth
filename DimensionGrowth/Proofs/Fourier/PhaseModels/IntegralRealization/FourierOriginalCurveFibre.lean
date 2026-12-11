/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveBranchModels
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveOpenChartFamily
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineOpenBranches
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleCurveFibre

/-! Compact cohomology of the original, possibly reducible constructible
Fourier curve, for its actual polynomial phase and any compactification. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients CurveInterpolation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The positive-dimensional irreducible components of a curve closure. -/
abbrev fourierCurveBranches {K : Type} [Field K] {n : ℕ} (S : Set (Vec K n)) :=
  {T : (vanishingIdeal K S).minimalPrimes // ¬T.val.IsMaximal}

theorem fourierCurve_ringNontrivial {K : Type} [Field K] {n : ℕ} (S : Set (Vec K n))
    (dim : affineDim S = 1) : Nontrivial (Poly K n ⧸ vanishingIdeal K S) := by
  cases subsingleton_or_nontrivial (Poly K n ⧸ vanishingIdeal K S) with
  | inl trivial =>
    rw [affineDim,ringKrullDim_eq_bot_of_subsingleton] at dim
    exact (WithBot.bot_ne_coe dim).elim
  | inr h => exact h

/-- Finite nontrivial characters vanish from degree two on. For the regular
character, each one-dimensional branch contributes one cyclic top group;
all degrees above two vanish at every precision. -/
def FourierFibreTopGroups {k R : Type} [Field k] [Fintype k] [CommRing R] [Nontrivial R]
    [Algebra k R] (r : R) {V Y : Scheme.{0}} (w : V ⟶ Spec (.of R)) (j : V ⟶ Y)
    [IsOpenImmersion j] (J : Type) : Prop :=
  let H (L : Type) [CommRing L] (ψ : AddChar k L) (i : ℕ) :=
    compactCohomology j ((arithmeticPullback w (ModuleCat.{0} L)).obj
      (characterSheaf r (finiteEtale_fibre k R r).1 ψ)) i
  (∀ (L : Type) [Field L] [Finite L] [CharP L 2] (ψ : AddChar k L), ψ ≠ 1 → ∀ d : ℕ,
    Subsingleton (H L ψ (d+2))) ∧
  (∀ a : ℕ, Nonempty (H (Level k a) (universal k (ZMod (2^a))) 2 ≃+ (J → ZMod (2^a)))) ∧
  ∀ a d : ℕ, Subsingleton (H (Level k a) (universal k (ZMod (2^a))) (d+3))

variable {k : Type} [Field k] [Fintype k] {n : ℕ}
    (S : Set (Vec (Alg k) n)) (P : Poly (Alg k) n) (dim : affineDim S = 1)
local notation "κ" => Alg k
local notation "I" => vanishingIdeal κ S

include dim in
theorem fourierCurve_cofiniteTopGroups (odd : ringChar k ≠ 2)
    (components : ∀ C, topComponent S C 1 → FourierComponentIntegralCover C P)
    (W : (Spec (.of (fourierComponentRing S))).Opens)
    (small : (Set.range W.ι)ᶜ.Finite)
    (M : TauCeti.Compactification (W.ι ≫ Spec.algebraMap (Alg k) (fourierComponentRing S))) :
    letI := fourierCurve_ringNontrivial S dim
    FourierFibreTopGroups (k := k) (Ideal.Quotient.mk (vanishingIdeal (Alg k) S) P)
      W.ι M.j (fourierCurveBranches S) := by
  classical
  let R := fourierComponentRing S
  let J := fourierCurveBranches S
  have : Nontrivial R := fourierCurve_ringNontrivial S dim
  have : Finite (I).minimalPrimes := ((I).finite_minimalPrimes_of_isNoetherianRing _).to_subtype
  have : Finite J := Subtype.finite
  rw [Scheme.Opens.range_ι] at small
  obtain ⟨s,good,separate,inside,cofinite⟩ := minimalPrimeOpens_in_cofinite I W small dim.le
  let q := Ideal.Quotient.mk I
  let a (t : J) := q (s t.val)
  let A (t : J) := Localization.Away (a t)
  obtain ⟨v,opens,fac,disj,smallV⟩ := principalBranches_in_open a W (fun t ↦ inside t.val t.property)
    (fun _ _ ne ↦ minimalPrimeOpens_disjoint I s separate (fun h ↦ ne (Subtype.ext h))) cofinite
  have groups (t : J) := fourierCurve_branchTopGroups S P dim odd components s good separate t.val t.property
  have dom (t : J) : IsDomain (A t) := (groups t).choose
  obtain ⟨N,coordinates⟩ := fourierAffineOpen_branchCoordinates (k := k) A W.ι M v fac disj smallV
  have each (t : J) := (groups t).choose_spec (N t)
  let r := q P
  refine ⟨?_,?_,?_⟩
  · intro L _ _ _ ψ nt d
    have branch (t : J) := (each t).1 L ψ nt d
    exact (coordinates r L ψ d).some.injective.subsingleton
  · intro a
    exact ⟨(coordinates r _ (universal k (ZMod (2^a))) 0).some.trans
      (AddEquiv.piCongrRight fun t ↦ ((each t).2.1 a).some)⟩
  · intro a d
    let e := (coordinates r _ (universal k (ZMod (2^a))) (d+1)).some
    refine ⟨fun x y ↦ e.injective ?_⟩
    funext t
    exact @Subsingleton.elim _ ((each t).2.2 a d) _ _

/-- Uniform finite-level theorem on the actual geometric Fourier fibre. -/
theorem fourier_uniformOriginalCurveFibre (b : ℕ) :
    ∃ p₀, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (p n m : ℕ) (T : Twists k p n m), (size : T.size b) → ∀ z w,
        (dim : affineDim (T.domain z) = 1) → w ∉ T.levelExceptions 1 z →
        let S := T.domain z
        letI := fourierCurve_ringNontrivial S dim
        let W := T.curveOpen size z dim.le
        let r := Ideal.Quotient.mk (vanishingIdeal (Alg k) S) (T.phasePolynomial z w)
        ∀ M : TauCeti.Compactification (W.ι ≫ Spec.algebraMap (Alg k) (fourierComponentRing S)),
          FourierFibreTopGroups (k := k) r W.ι M.j (fourierCurveBranches S) := by
  obtain ⟨s,all⟩ := fourier_uniformComponentIntegralCover b
  refine ⟨max 2 s,?_⟩
  intro k _ _ hi p n m T size z w dim out S W r M
  have h := all k ((le_max_right ..).trans_lt hi) p n m T size z w 1 zero_lt_one (by simpa using dim) out
  exact fourierCurve_cofiniteTopGroups S (T.phasePolynomial z w) dim (ne_of_gt ((le_max_left ..).trans_lt hi))
    h W (T.curveOpen_cofinite size z dim.le) M

end DimensionGrowth
