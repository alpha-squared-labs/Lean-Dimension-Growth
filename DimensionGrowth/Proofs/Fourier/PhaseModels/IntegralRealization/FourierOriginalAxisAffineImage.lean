/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseAxisCoordinateImage

/-! The closure, in the original affine coordinates after scalar extension, of
each generic branch cut out by the chosen phase line. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped TensorProduct
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist

theorem phaseAxis_genericPrime_constant {K Ω A : Type} [Field K] [Field Ω] [Algebra K Ω] [CommRing A] [Algebra K A]
    {e : ℕ} (y : Fin e → A) (t : Fin e) (c : Fin e → Ω) (g : Poly K e) (live : phaseAxisMap t c g ≠ 0) :
    let φ := (aeval (R := K) y).toRingHom
    let R := Localization.Away g
    let B := Localization.Away (φ g)
    letI := (IsLocalization.Away.map R B φ g).toAlgebra
    letI := (phaseAxisGeneric t c g live).toAlgebra
    ∀ (Q : PrimeSpectrum (RatFunc Ω ⊗[R] B)) (a : K),
      algebraMap _ Q.asIdeal.ResidueField (Algebra.TensorProduct.includeRight (R := R) (A := RatFunc Ω)
        (algebraMap A B (algebraMap K A a))) =
          algebraMap (RatFunc Ω) Q.asIdeal.ResidueField (algebraMap Ω (RatFunc Ω) (algebraMap K Ω a)) := by
  let φ := (aeval (R := K) y).toRingHom
  let R := Localization.Away g
  let B := Localization.Away (φ g)
  let f := IsLocalization.Away.map R B φ g
  let u := phaseAxisGeneric t c g live
  let := f.toAlgebra
  let := u.toAlgebra
  dsimp only
  intro Q a
  let v := algebraMap (Poly K e) R (C a)
  have lhs : algebraMap R B v = algebraMap A B (algebraMap K A a) := by
    change f (algebraMap (Poly K e) R (C a)) = _
    simp [f,IsLocalization.Away.map,IsLocalization.map_eq,φ]
  have rhs : algebraMap R (RatFunc Ω) v = algebraMap Ω (RatFunc Ω) (algebraMap K Ω a) := by
    change u (algebraMap (Poly K e) R (C a)) = _
    unfold u phaseAxisGeneric
    rw [IsLocalization.Away.lift_eq]
    simp [phaseAxisMap]
  rw [← lhs,AlgHom.commutes,IsScalarTower.algebraMap_apply R (RatFunc Ω) (RatFunc Ω ⊗[R] B),rhs,
    ← IsScalarTower.algebraMap_apply]

/-- Extend the original coordinate point to the constants of the line. Its
image is the coordinate ring of the schematic closure in affine space. -/
def phaseAxisCoordinatePoint {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] [Field E] [Algebra Ω E]
    {n : ℕ} (v : Poly K n →+* E) : Poly Ω n →ₐ[Ω] E :=
  aeval (fun i ↦ v (X i))

theorem phaseAxisCoordinatePoint_map {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] [Field E] [Algebra Ω E]
    {n : ℕ} (v : Poly K n →+* E) (scalars : ∀ a, v (C a) = algebraMap Ω E (algebraMap K Ω a)) (P : Poly K n) :
    phaseAxisCoordinatePoint (Ω := Ω) v (map (algebraMap K Ω) P) = v P := by
  have eq : (phaseAxisCoordinatePoint (Ω := Ω) v).toRingHom.comp (map (algebraMap K Ω)) = v := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [phaseAxisCoordinatePoint] using (scalars a).symm
    · intro j
      simp [phaseAxisCoordinatePoint]
  exact RingHom.congr_fun eq P

/-- For every generic prime of a nonempty marked line, the image of the
original affine coordinates over the geometric constants is itself a curve.
The cohomology calculation uses the original polynomial on this image. -/
theorem FourierPhaseProjectionChartData.originalAxisImage {k : Type} [Field k] [Fintype k] {n e N : ℕ}
    {S C : Set (Vec (Alg k) n)} {P : Poly (Alg k) n} {prime : (vanishingIdeal (Alg k) C).IsPrime}
    {y : Fin e → Poly (Alg k) n} {t : Fin e} {g : Poly (Alg k) e}
    (chart : FourierPhaseProjectionChartData S C P e N prime y t g) (odd : ringChar k ≠ 2) (high : N < ringChar k)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (Alg k) Ω] [Algebra k Ω] [IsScalarTower k (Alg k) Ω]
    (c : Fin e → Ω) (live : phaseAxisMap t c g ≠ 0) :
    let K := Alg k
    let A := fourierComponentRing C
    let q := Ideal.Quotient.mkₐ K (vanishingIdeal K C)
    let φ := (aeval (R := K) (q ∘ y)).toRingHom
    let R := Localization.Away g
    let B := Localization.Away (φ g)
    letI := (IsLocalization.Away.map R B φ g).toAlgebra
    letI := (phaseAxisGeneric t c g live).toAlgebra
    ∀ Q : PrimeSpectrum (RatFunc Ω ⊗[R] B),
      let E := Q.asIdeal.ResidueField
      letI := ((algebraMap (RatFunc Ω) E).comp (algebraMap Ω (RatFunc Ω))).toAlgebra
      let v := (algebraMap _ E).comp ((Algebra.TensorProduct.includeRight (R := R) (A := RatFunc Ω)).toRingHom.comp
        ((algebraMap A B).comp q.toRingHom))
      let f := phaseAxisCoordinatePoint (Ω := Ω) v
      let V := f.range
      letI := ((algebraMap Ω V).comp (algebraMap k Ω)).toAlgebra
      ringKrullDim V = 1 ∧ Nonempty (TauCeti.Compactification (Spec.algebraMap Ω V)) ∧
        ∀ M : TauCeti.Compactification (Spec.algebraMap Ω V),
          FourierCurveTopGroups (k := k) (f.rangeRestrict (map (algebraMap K Ω) P)) M.j := by
  intro K A q φ R B
  let := (IsLocalization.Away.map R B φ g).toAlgebra
  let := (phaseAxisGeneric t c g live).toAlgebra
  intro Q E
  let := ((algebraMap (RatFunc Ω) E).comp (algebraMap Ω (RatFunc Ω))).toAlgebra
  intro v f V
  let := ((algebraMap Ω V).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower Ω (RatFunc Ω) E := .of_algebraMap_eq' rfl
  obtain ⟨mark,_,_,_,_,bound,rank,_,fin,_,_⟩ := chart
  have : Module.Finite R B := (IsFinite.SpecMap_iff _).mp fin
  obtain ⟨fd,le⟩ := finiteFibre_residueDegree (L := RatFunc Ω) Q
  have small : Module.finrank (RatFunc Ω) E < ringChar k :=
    (le.trans ((rank (RatFunc Ω)).le.trans bound)).trans_lt high
  have scalars (a : K) : v (MvPolynomial.C a) = algebraMap Ω E (algebraMap K Ω a) :=
    phaseAxis_genericPrime_constant (q ∘ y) t c g live Q a
  have value : f (map (algebraMap K Ω) P) = algebraMap (RatFunc Ω) E RatFunc.X := by
    rw [show f (map (algebraMap K Ω) P) = v P from phaseAxisCoordinatePoint_map v scalars P]
    have eq := phaseAxis_genericPrime_value (q ∘ y) t c g live Q
    change algebraMap (RatFunc Ω ⊗[R] B) Q.asIdeal.ResidueField
      (Algebra.TensorProduct.includeRight (R := R) (A := RatFunc Ω) (algebraMap A B (q P))) = _
    simpa only [Function.comp_apply,mark] using eq
  exact ⟨phaseAxis_coordinateImage_dimension f _ value,phaseAxis_coordinateImage_groups (k := k) odd small f _ value⟩

end DimensionGrowth
