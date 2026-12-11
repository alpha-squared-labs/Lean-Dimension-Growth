/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiGeometricFibres
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierWeightedFiniteFibres
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteOpenRanks
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteKummerRanks
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveDoubleContactInterpolation

/-! Compact ranks on finite geometric fibres of arbitrary bounded phases.
On a finite domain every phase and unit has a polynomial representative.
This identifies the positive ranks of the shared realization even when the
given functions have arbitrary values away from the fibre. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Module
namespace DimensionGrowth
open FourierConstructibleCurve EllipticArtinSchreier

private theorem finiteFibre_polynomial {K : Type} [Field K] {n : ℕ} {S : Set (Vec K n)}
    (finite : S.Finite) (v : Vec K n → K) : ∃ P : Poly K n, ∀ x ∈ S, eval x P = v x := by
  let := finite.fintype
  let e (x : S) : Poly K n →ₐ[K] K := aeval x.val
  have distinct : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    funext i
    simpa [e] using DFunLike.congr_fun h (X i)
  obtain ⟨P,values⟩ := CurveInterpolation.rationalPoint_interpolation e distinct (fun x ↦ v x.val)
  exact ⟨P,fun x hx ↦ values ⟨x,hx⟩⟩

variable {k : Type} [Field k] [Fintype k] {p n b : ℕ}
local notation "Ω" => Alg k

private def finiteConstructiblePhase {S : Set (Vec Ω n)} (finite : S.Finite)
    (pt : S.Nonempty) (cx : ∃ c, complexity S c) (v : Vec Ω n → Ω) :
    ConstructiblePhaseModel (k := k) S v :=
  let interp := finiteFibre_polynomial finite v
  { polynomialConstructibleModel S interp.choose cx pt with evaluation_eq := fun x hx ↦ interp.choose_spec x.val hx }

omit [Fintype k] in
private theorem fibreUnit_nonzero (A : Phase k p n) (size : A.bounded b) (z : Vec Ω p) :
    ∀ x ∈ A.domain z, A.unit z x ≠ 0 := by
  intro x hx
  have belongs : Fin.append z x ∈ joint A.domain := by simpa [joint,front,back] using hx
  simpa using size.2.2.2.2.2 (Fin.append z x) belongs

/-- All positive compact ranks vanish on a finite geometric fibre. The
additive character may be trivial and the quadratic unit may vary by point. -/
theorem geometricRanks_finiteFibre_positive (base : EtaleData) (ι : Coeff →+* ℂ)
    (A : Phase k p n) (size : A.bounded b) (z : Vec Ω p) (finite : (A.domain z).Finite)
    (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ) (d : ℕ) :
    (base.withGeometricRanks ι).rank A ψ z (d+1) = 0 := by
  classical
  let S := A.domain z
  have small : affineDim S ≤ 0 := affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite finite)
  have low : affineDim S ≤ 1 := small.trans (by decide)
  by_cases pt : S.Nonempty
  · have cx : ∃ c, complexity S c :=
      Phase.nullaryDomain_constructible (A.geometricFibre_bounded size z)
    by_cases one : ∀ x ∈ S, A.unit z x = 1
    · obtain ⟨P,hP⟩ := finiteFibre_polynomial finite (A.value z)
      let M : OpenPhaseModel S (A.value z) := {
        polynomialOpenModel S P cx pt low with evaluation_eq := fun x hx ↦ hP x.val hx }
      have := ModuleCat.isZero_iff_subsingleton.mp (M.zeroDimensional_compactModule small ι ψ d)
      exact (geometricRanks_low base ι A ψ z _ low).trans
        ((geometricOpenRanks_eq base ι A ψ z _ one M).trans finrank_zero_of_subsingleton)
    · let M := finiteConstructiblePhase finite pt cx (A.value z)
      let U := finiteConstructiblePhase finite pt cx (A.unit z)
      have nonzero := fibreUnit_nonzero A size z
      have := ModuleCat.isZero_iff_subsingleton.mp (M.signCompactModule_zeroDimensional U nonzero odd ι ψ d small)
      exact (geometricRanks_kummer base ι A ψ z _ M U nonzero odd one).trans finrank_zero_of_subsingleton
  · exact (geometricRanks_low base ι A ψ z _ low).trans
      (geometricOpenRanks_empty base ι A ψ z _ (Set.not_nonempty_iff_eq_empty.mp pt))

/-- For every truncation containing degree zero the finite-fibre Betti sum
is exactly the degree-zero rank. -/
theorem geometricRanks_finiteFibre_sum (base : EtaleData) (ι : Coeff →+* ℂ)
    (A : Phase k p n) (size : A.bounded b) (z : Vec Ω p) (finite : (A.domain z).Finite)
    (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ) (a : ℕ) :
    (∑ i ∈ Finset.range (a+1), (base.withGeometricRanks ι).rank A ψ z i) =
      (base.withGeometricRanks ι).rank A ψ z 0 := by
  apply Finset.sum_eq_single 0
  · intro i _ hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    exact geometricRanks_finiteFibre_positive base ι A size z finite odd ψ j
  · simp

/-- For an arbitrary phase with trivial quadratic unit on a finite fibre,
the zeroth rank is the exact geometric point count. -/
theorem geometricRanks_finiteFibre_unweighted_zero (base : EtaleData) (ι : Coeff →+* ℂ)
    (A : Phase k p n) (size : A.bounded b) (z : Vec Ω p) (finite : (A.domain z).Finite)
    (one : ∀ x ∈ A.domain z, A.unit z x = 1) (ψ : AddChar k ℂ) :
    (base.withGeometricRanks ι).rank A ψ z 0 = (A.domain z).ncard := by
  let S := A.domain z
  have small : affineDim S ≤ 0 := affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite finite)
  have low : affineDim S ≤ 1 := small.trans (by decide)
  apply (geometricRanks_low base ι A ψ z 0 low).trans
  by_cases pt : S.Nonempty
  · have cx : ∃ c, complexity S c := Phase.nullaryDomain_constructible (A.geometricFibre_bounded size z)
    obtain ⟨P,hP⟩ := finiteFibre_polynomial finite (A.value z)
    let M : OpenPhaseModel S (A.value z) := {
      polynomialOpenModel S P cx pt low with evaluation_eq := fun x hx ↦ hP x.val hx }
    exact (geometricOpenRanks_eq base ι A ψ z 0 one M).trans (bettiFiniteOpen_rank S P cx pt finite ι ψ)
  · have eq : A.domain z = ∅ := Set.not_nonempty_iff_eq_empty.mp pt
    exact (geometricOpenRanks_empty base ι A ψ z 0 eq).trans (by rw [eq,Set.ncard_empty])

/-- Each point of a finite geometric fibre contributes one dimension in
degree zero, for a varying quadratic unit and every additive character. -/
theorem geometricRanks_finiteFibre_zero (base : EtaleData) (ι : Coeff →+* ℂ)
    (A : Phase k p n) (size : A.bounded b) (z : Vec Ω p) (finite : (A.domain z).Finite)
    (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ) :
    (base.withGeometricRanks ι).rank A ψ z 0 = (A.domain z).ncard := by
  classical
  let S := A.domain z
  by_cases one : ∀ x ∈ S, A.unit z x = 1
  · exact geometricRanks_finiteFibre_unweighted_zero base ι A size z finite one ψ
  have pt : S.Nonempty := by
    by_contra h
    exact one (fun x hx ↦ (h ⟨x,hx⟩).elim)
  have cx : ∃ c, complexity S c := Phase.nullaryDomain_constructible (A.geometricFibre_bounded size z)
  let M := finiteConstructiblePhase finite pt cx (A.value z)
  let U := finiteConstructiblePhase finite pt cx (A.unit z)
  have nonzero := fibreUnit_nonzero A size z
  exact (geometricRanks_kummer base ι A ψ z _ M U nonzero odd one).trans
    (M.bettiFiniteSign_rank U nonzero finite odd ι ψ)

/-- Uniform compact Betti estimates on infinite geometric domains with
no external parameters, at each fixed ambient dimension and complexity. -/
@[expose] def InfiniteFibreBetti (H : EtaleData) : Prop :=
  ∀ n b : ℕ, ∃ C p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] (A : Phase k 0 n)
    (ψ : AddChar k ℂ), p₀ < ringChar k → A.bounded b → ψ ≠ 1 → (A.domain 0).Infinite →
      (∑ i ∈ Finset.range (2*n+1), H.rank A ψ 0 i) ≤ C ∧ ∀ i > 2*n, H.rank A ψ 0 i = 0

theorem uniformBetti_iff_infiniteFibre (base : EtaleData) (ι : Coeff →+* ℂ) :
    Claim.uniformBetti (base.withGeometricRanks ι) ↔ InfiniteFibreBetti (base.withGeometricRanks ι) := by
  rw [uniformBetti_iff_fixedArity _ (geometricRanks_fibre base ι)]
  constructor
  · intro fixed n b
    obtain ⟨C,p,est⟩ := fixed n b
    exact ⟨C,p,fun k _ _ A ψ good size nt _ ↦ est k A ψ good size nt⟩
  · intro inf n b
    obtain ⟨C,p,est⟩ := inf n b
    obtain ⟨L,_,card⟩ := finiteConstructible_card b n
    refine ⟨max C ⌈L⌉₊,max 2 p,?_⟩
    intro k _ _ A ψ good size nt
    by_cases finite : (A.domain 0).Finite
    · have odd : ringChar k ≠ 2 := ne_of_gt ((le_max_left 2 p).trans_lt good)
      rw [geometricRanks_finiteFibre_sum base ι A size 0 finite odd ψ,
        geometricRanks_finiteFibre_zero base ι A size 0 finite odd ψ]
      have pointBound := (card (Alg k) _ (Phase.nullaryDomain_complexity size) finite).2
      refine ⟨(Nat.cast_le.mp (pointBound.trans (Nat.le_ceil L))).trans (le_max_right ..),?_⟩
      intro i hi
      obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      exact geometricRanks_finiteFibre_positive base ι A size 0 finite odd ψ d
    · obtain ⟨total,high⟩ := est k A ψ ((le_max_right 2 p).trans_lt good) size nt finite
      exact ⟨total.trans (le_max_left ..),high⟩

end DimensionGrowth
