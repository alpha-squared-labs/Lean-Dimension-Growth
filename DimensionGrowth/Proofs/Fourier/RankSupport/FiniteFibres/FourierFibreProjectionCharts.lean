/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierMarkedEtaleProjection
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveComponentVanishing
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveMinimalPrimeOpens
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! The actual constructible Fourier fibre has disjoint dense finite étale charts
on all its top components in arbitrary positive dimension. A coordinate of the
target is the original phase, and the deleted locus has smaller dimension. -/

@[expose] public noncomputable section
open MvPolynomial AlgebraicGeometry CategoryTheory
open scoped Classical
namespace DimensionGrowth

/-- The full inverse image of the target principal open is inside the original
domain and avoids every other component of its closure. -/
def FourierPhaseProjectionChartData {k : Type} [Field k] [Fintype k] {n : ℕ} (S C : Set (Vec (Alg k) n))
    (P : Poly (Alg k) n) (e N : ℕ) (prime : (vanishingIdeal (Alg k) C).IsPrime)
    (y : Fin e → Poly (Alg k) n) (t : Fin e) (g : Poly (Alg k) e) : Prop :=
  letI := prime
  let K := Alg k
  let A := fourierComponentRing C
  let F := FractionRing A
  let q := Ideal.Quotient.mkₐ K (vanishingIdeal K C)
  y t = P ∧
    (∀ i, y i = P ∨ ∃ j, y i = X j) ∧ g ≠ 0 ∧
    let φ := (aeval (R := K) (q ∘ y)).toRingHom
    let cut := aeval y g
    let f := IsLocalization.Away.map (Localization.Away g) (Localization.Away (φ g)) φ g
    let v := algebraMap A F ∘ q ∘ y
    let E := IntermediateField.adjoin K (Set.range v)
    AlgebraicIndependent K v ∧ FiniteDimensional E F ∧ Module.finrank E F ≤ N ∧
    fieldFibreDegree f (Module.finrank E F) ∧ φ g ≠ 0 ∧ IsFinite (Spec.map (CommRingCat.ofHom f)) ∧ Etale (Spec.map (CommRingCat.ofHom f)) ∧
    (∀ x ∈ C, eval x cut ≠ 0 → x ∈ S ∧
      ∀ Q ∈ (vanishingIdeal K S).minimalPrimes, Q ≠ vanishingIdeal K C → x ∉ zeroLocus K Q) ∧
    affineDim {x ∈ C | eval x cut = 0} + 1 ≤ e ∧
    IsDomain (ArtinSchreierTwist.Cover k (algebraMap A (Localization.Away (φ g)) (q P)))

def FourierPhaseProjectionChart {k : Type} [Field k] [Fintype k] {n : ℕ} (S C : Set (Vec (Alg k) n))
    (P : Poly (Alg k) n) (e N : ℕ) (prime : (vanishingIdeal (Alg k) C).IsPrime) : Prop :=
  ∃ y t g, FourierPhaseProjectionChartData S C P e N prime y t g

/-- Outside the constant-phase exceptions the characteristic cutoff and the
generic degree bound depend only on the size of the original Fourier family. -/
theorem fourier_uniformPhaseProjectionCharts (b : ℕ) :
    ∃ N, ∀ (k : Type) [Field k] [Fintype k], N < ringChar k →
      ∀ (p n m : ℕ) (T : Twists k p n m), T.size b → ∀ z w (e : ℕ), 0 < e →
        affineDim (T.domain z) = e → w ∉ T.levelExceptions e z →
        ∀ C (top : topComponent (T.domain z) C e),
          FourierPhaseProjectionChart (T.domain z) C (T.phasePolynomial z w) e N top.2.1 := by
  choose cutoff marked using fun n e ↦ fourierPhase_uniformMarkedProjection n e b b
  let dims := Finset.range (b+1)
  let bound := dims.sup fun n ↦ dims.sup (cutoff n)
  obtain ⟨p₀,covers⟩ := fourier_uniformComponentIntegralCover b
  refine ⟨max bound p₀,?_⟩
  intro k _ _ high p n m T size z w e pos dim out C top
  let K := Alg k
  let S := T.domain z
  let I := vanishingIdeal K S
  let J := vanishingIdeal K C
  let A := fourierComponentRing C
  let F := FractionRing A
  let q := Ideal.Quotient.mkₐ K J
  let P := T.phasePolynomial z w
  have : J.IsPrime := top.2.1
  have : IsDomain A := Ideal.Quotient.isDomain J
  have fibre := T.baseFibre_complexity size z
  have nsmall := size.2.2.2.1.1.1
  have ambient := (affineDim_mono (Set.subset_univ (T.domain z))).trans_eq (affineDim_univ n)
  rw [dim] at ambient
  have en : e ≤ n := by exact_mod_cast ambient
  have degreeBound : cutoff n e ≤ bound := (Finset.le_sup (f := cutoff n) (Finset.mem_range.mpr (by omega : e < b+1))).trans
    (Finset.le_sup (f := fun n ↦ dims.sup (cutoff n)) (Finset.mem_range.mpr (by omega : n < b+1)))
  have diff : ∃ x ∈ C, ∃ y ∈ C, eval x P ≠ eval y P := by
    by_contra! same
    apply out
    apply (T.levelExceptions_iff z w dim pos).mpr
    exact ⟨C,top,fun x hx y hy ↦ by simpa only [P,T.phasePolynomial_eval] using same x hx y hy⟩
  obtain ⟨y,t,mark,coords,ind,fd,degree⟩ := marked n e K S C P fibre dim top (T.phasePolynomial_degree size z w) diff F
  let E := IntermediateField.adjoin K (Set.range (algebraMap A F ∘ q ∘ y))
  have : FiniteDimensional E F := fd
  have : Algebra.IsSeparable E F := Algebra.IsSeparable.of_isIntegral_of_finrank_lt E (by
    have eq : ringChar E = ringChar k := by
      exact ((Algebra.ringChar_eq k K).trans (Algebra.ringChar_eq K E)).symm
    rw [eq]
    exact (degree.trans (degreeBound.trans (le_max_left ..))).trans_lt high)
  obtain ⟨h,nh,inS⟩ := fourierComponent_principalInDomain ⟨_,fibre⟩ dim top
  have minJ : J ∈ I.minimalPrimes := topComponent_minimalPrime dim top
  let j : I.minimalPrimes := ⟨J,minJ⟩
  obtain ⟨s,unit,other⟩ := CurveInterpolation.minimalPrime_separators I
  let seed := h * s j
  have nz : q seed ≠ 0 := fun eq ↦ (top.2.1.mem_or_mem (Ideal.Quotient.eq_zero_iff_mem.mp eq)).elim nh (unit j)
  let φ := (aeval (R := K) (q ∘ y)).toRingHom
  obtain ⟨g,ng,div,nonzero,finite,etale,rank⟩ := finiteEtale_coordinateChart (q ∘ y) (q seed) nz F ind
  let cut := aeval y g
  have comp : q.comp (aeval y) = aeval (q ∘ y) := by ext i; simp
  have eqCut : q cut = φ g := DFunLike.congr_fun comp g
  have seedDiv : q seed ∣ q cut := eqCut.symm ▸ div
  have inside (x : Vec K n) (hx : x ∈ C) (nc : eval x cut ≠ 0) : eval x seed ≠ 0 := by
    obtain ⟨v,hv⟩ := seedDiv
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective v
    have rel : cut-seed*a ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by
      change q (cut-seed*a) = 0
      rw [map_sub,map_mul,hv]; exact sub_self _)
    have val := rel x hx
    change eval x (cut-seed*a) = 0 at val
    rw [map_sub,map_mul,sub_eq_zero] at val
    exact fun hz ↦ nc (by rw [val,hz,zero_mul])
  let bad := {x ∈ C | eval x cut = 0}
  have le : J ≤ vanishingIdeal K bad := fun f hf x hx ↦ hf x hx.1
  have small := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor le)
    (Ideal.Quotient.factor_surjective le)
    (mem_nonZeroDivisors_of_ne_zero (show q cut ≠ 0 from fun eq ↦ nonzero (eqCut.symm.trans eq)))
    (show Ideal.Quotient.factor le (q cut) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr fun _ hx ↦ hx.2)
  obtain ⟨i,inj,fac⟩ := CurveInterpolation.curve_away_fraction_embedding (F := F) (φ g) nonzero
  have : IsDomain (Localization.Away (φ g)) := IsLocalization.Away.isDomain _ nonzero
  have integral := covers k ((le_max_right ..).trans_lt high) p n m T size z w e pos dim out C top
  refine ⟨y,t,g,mark,coords,ng,ind,fd,degree.trans (degreeBound.trans (le_max_left ..)),rank,nonzero,
    (IsFinite.SpecMap_iff _).mpr finite,(HasRingHomProperty.Spec_iff (P := @Etale)).mpr etale,?_,
    small.trans_eq top.2.2.1,?_⟩
  · intro x hx nc
    have notZero := inside x hx nc
    change eval x (h*s j) ≠ 0 at notZero
    rw [map_mul] at notZero
    refine ⟨inS x hx (left_ne_zero_of_mul notZero),?_⟩
    intro Q hQ ne on
    have mem := other j (⟨Q,hQ⟩ : I.minimalPrimes) (fun eq ↦ ne (congrArg Subtype.val eq).symm)
    exact right_ne_zero_of_mul notZero (on (s j) mem)
  · apply integral F F (by simp) _ i inj
    change (i.comp (algebraMap A (Localization.Away (φ g)))) (q P) = _
    rw [fac]
    rfl

end DimensionGrowth
