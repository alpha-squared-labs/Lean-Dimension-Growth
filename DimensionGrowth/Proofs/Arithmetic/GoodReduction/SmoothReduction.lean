/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ChartProjection
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleReduction
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Good reduction for a polynomial family of fixed presentation.
The parameter bound is chosen before specialization to the equation. -/

public noncomputable section
open MvPolynomial NumberField
namespace DimensionGrowth

/-- In a fixed polynomial family over an integral parameter ring, having
a geometric singular vector with nonzero j-th coordinate is constructible. -/
theorem singularChart_constructible {R : Type} [CommRing R] {n : ℕ} (P : Poly R n) (j : Fin n) :
    ∃ W : Set (PrimeSpectrum R), Topology.IsConstructible W ∧
      ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : R →+* k),
        (⟨RingHom.ker φ,RingHom.ker_isPrime _⟩ : PrimeSpectrum R) ∈ W ↔
          ∃ x ∈ singularCone (MvPolynomial.map φ P), x j ≠ 0 := by
  let E : Fin (n+1) → Poly R n := Fin.cons P (fun i ↦ pderiv i P)
  obtain ⟨T,test⟩ := chart_elimination_over_parameters (X j) E
  refine ⟨T.toSet,T.isConstructible_toSet,?_⟩
  intro k _ _ φ
  let p : PrimeSpectrum R := ⟨RingHom.ker φ,RingHom.ker_isPrime _⟩
  have criterion : p ∈ T.toSet ↔ ∃ U ∈ T, (∀ i, φ (U.g i) = 0) ∧ φ U.f ≠ 0 := by
    simp [PrimeSpectrum.ConstructibleSetData.toSet,PrimeSpectrum.BasicConstructibleSetData.toSet,
      PrimeSpectrum.mem_zeroLocus,p,Set.range_subset_iff,RingHom.mem_ker,and_left_comm]
  rw [criterion,← test k φ]
  constructor
  · rintro ⟨x,eqs,ne⟩
    refine ⟨x,⟨?_,fun i ↦ ?_⟩,by simpa using ne⟩
    · simpa [eval_map,E] using eqs 0
    · simpa [pderiv_map,eval_map,E] using eqs i.succ
  · rintro ⟨x,⟨on,der⟩,ne⟩
    refine ⟨x,?_,by simpa using ne⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa [eval_map,E] using on
    | succ i => simpa [pderiv_map,eval_map,E] using der i

/-- Smoothness away from the origin over the generic algebraic closure
persists at a prime in the specified dyadic interval. The same prime
works over every algebraically closed extension of its residue field. -/
theorem smoothFamily_goodPrime (good : Claim.goodReduction) (K : Type) [Field K] [NumberField K]
    {p n : ℕ} (P : Poly (Poly ℤ p) n) (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ X ≥ B^η, ∀ t : Vec (𝓞 K) p,
      (∀ i, integralWidth (t i : K) (B^A)) →
      let F := MvPolynomial.map (aeval t : Poly ℤ p →ₐ[ℤ] 𝓞 K).toRingHom P
      singularCone (geometric (MvPolynomial.map (algebraMap (𝓞 K) K) F)) ⊆ {0} →
      ∃ q : PrimeSpectrum (𝓞 K), q.asIdeal ∈ primeDyad K X ∧ q.asIdeal.absNorm.Prime ∧
        ∀ (l : Type) [Field l] [IsAlgClosed l] (ρ : 𝓞 K →+* l), RingHom.ker ρ = q.asIdeal →
          singularCone (MvPolynomial.map ρ F) ⊆ {0} := by
  classical
  choose W cons spec using singularChart_constructible P
  obtain ⟨B₀,choosePrime⟩ := constructibleGoodPrime good K W cons A η hA hη
  refine ⟨B₀,?_⟩
  intro B hB X hX t size F smooth
  let φ := (aeval t : Poly ℤ p →ₐ[ℤ] 𝓞 K).toRingHom
  let ι := (algebraMap K (Alg K)).comp (algebraMap (𝓞 K) K)
  have generic : singularCone (MvPolynomial.map ι F) ⊆ {0} := by
    simpa only [geometric,map_map,ι] using smooth
  have nι : RingHom.ker ι = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot ι).mp ((algebraMap K (Alg K)).injective.comp RingOfIntegers.coe_injective)
  have chart (s : PrimeSpectrum (𝓞 K)) (l : Type) [Field l] [IsAlgClosed l]
      (ρ : 𝓞 K →+* l) (ker : RingHom.ker ρ = s.asIdeal) (j : Fin n) :
      PrimeSpectrum.comap φ s ∈ W j ↔ ∃ x ∈ singularCone (MvPolynomial.map ρ F), x j ≠ 0 := by
    have eq : PrimeSpectrum.comap φ s = ⟨RingHom.ker (ρ.comp φ),RingHom.ker_isPrime _⟩ := by
      apply PrimeSpectrum.ext
      exact Ideal.ext fun z ↦ (show φ z ∈ s.asIdeal ↔ ρ (φ z) = 0 by rw [← ker]; rfl)
    rw [eq]
    simpa only [F,map_map,φ] using spec j l (ρ.comp φ)
  obtain ⟨q,hq,prime,preserve⟩ := choosePrime B hB X hX t size
  refine ⟨q,hq,prime,?_⟩
  intro l _ _ ρ ker x hx
  change x = 0
  by_contra nx
  obtain ⟨j,nj⟩ := Function.ne_iff.mp nx
  have bad := (chart q l ρ ker j).mpr ⟨x,hx,nj⟩
  obtain ⟨y,hy,ne⟩ := (chart ⟨⊥,inferInstance⟩ (Alg K) ι nι j).mp ((preserve j).mp bad)
  exact ne (congrFun (show y = 0 from generic hy) j)

/-- Descent from geometric smoothness to the rational singular locus. -/
theorem singularCone_baseField {k : Type} [Field k] {n : ℕ} {F : Poly k n}
    (smooth : singularCone (geometric F) ⊆ {0}) : singularCone F ⊆ {0} := by
  intro x hx
  let ι := algebraMap k (Alg k)
  have lifts : ι ∘ x ∈ singularCone (geometric F) := by
    refine ⟨?_,fun i ↦ ?_⟩
    · change eval (ι ∘ x) (MvPolynomial.map ι F) = 0
      rw [← map_eval,hx.1,map_zero]
    · change eval (ι ∘ x) (pderiv i (MvPolynomial.map ι F)) = 0
      rw [pderiv_map,← map_eval,hx.2 i,map_zero]
  have eq : ι ∘ x = 0 := smooth lifts
  exact funext fun i ↦ (map_eq_zero_iff ι ι.injective).mp (congrFun eq i)

end DimensionGrowth
