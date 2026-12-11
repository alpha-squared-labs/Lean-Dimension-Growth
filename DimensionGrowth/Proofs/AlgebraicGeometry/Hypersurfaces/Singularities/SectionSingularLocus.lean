/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.TangentCurveSections
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! The two curve incidences of the cubic fourfold count exhaust positive-dimensional
projective singular loci. We compare the Jacobian of the actual restricted
equation with its ambient gradients for every injective parametrization. -/

public noncomputable section
open MvPolynomial Matrix
open scoped BigOperators
namespace DimensionGrowth

variable {k : Type} [Field k] {m n : ℕ}

theorem gradientAt_linearPullback (L : Vec k m →ₗ[k] Vec k n) (F : Poly k n) (x : Vec k m) (i : Fin m) :
    gradientAt (linearPullback L F) x i = ∑ j, gradientAt F (L x) j * L.toMatrix' j i := by
  change eval x (pderiv i (aeval (fun j ↦ linForm (L.toMatrix' j)) F)) = _
  rw [pderiv_aeval, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [pderiv_linForm, map_mul, eval_C]
  exact congrArg (· * L.toMatrix' j i) (eval_linearPullback L x (pderiv j F))

/-- A point of the restricted hypersurface is singular precisely when
its ambient gradient annihilates the whole linear section. -/
theorem singular_linearPullback_iff (L : Vec k m →ₗ[k] Vec k n) (F : Poly k n) (x : Vec k m) :
    x ∈ singularCone (linearPullback L F) ↔ eval (L x) F = 0 ∧
      ∀ v ∈ LinearMap.range L, dot v (gradientAt F (L x)) = 0 := by
  classical
  have transpose (b : Vec k m) : dot (L b) (gradientAt F (L x)) =
      ∑ i, b i * gradientAt (linearPullback L F) x i := by
    rw [← L.toMatrix'_mulVec b]
    simp only [dot, Matrix.mulVec, dotProduct, Finset.sum_mul, gradientAt_linearPullback, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  change eval x (linearPullback L F) = 0 ∧ (∀ i, gradientAt (linearPullback L F) x i = 0) ↔ _
  rw [eval_linearPullback]
  apply and_congr_right
  intro _
  constructor
  · rintro zero _ ⟨b, rfl⟩
    simp [transpose, zero]
  · intro zero i
    have eq := zero (L (Pi.single i 1)) ⟨_, rfl⟩
    simpa [transpose, Pi.single_apply] using eq

theorem dimAtMost_union {d : ℕ} {S T : Set (Vec k n)} (hs : dimAtMost S d) (ht : dimAtMost T d) :
    dimAtMost (S ∪ T) d := by
  let V := ![S, T]
  have eq : (⋃ i : Fin 2, V i) = S ∪ T := by ext x; simp [V, Fin.exists_fin_succ]
  rw [← eq]
  exact dimAtMost_iUnion_fin V (fun i ↦ by fin_cases i <;> first | exact hs | exact ht)

/-- A restricted cubic with a positive-dimensional projective singular
locus has a curve in the original singular locus or a curve of smooth
tangencies. This includes the identically zero restriction. -/
theorem positiveSingularSection_alternative (L : Vec k m →ₗ[k] Vec k n) (hinj : Function.Injective L)
    {F : Poly k n} (cubic : F.IsHomogeneous 3) (bad : ¬ dimAtMost (singularCone (linearPullback L F)) 1) :
    (¬ dimAtMost (singularCone F ∩ (LinearMap.range L : Set _)) 1) ∨
      ¬ dimAtMost (smoothTangencies F (LinearMap.range L)) 1 := by
  by_contra! h
  let S := (singularCone F ∩ (LinearMap.range L : Set _)) ∪ smoothTangencies F (LinearMap.range L)
  have dim : dimAtMost S 1 := dimAtMost_union (d := 1) h.1 h.2
  obtain ⟨J, inv⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  apply bad (dimAtMost_of_affineDim_le _ ((linearImage_dimension_le S _ L J ?_ (fun x _ ↦ DFunLike.congr_fun inv x)).trans
    (affineDim_le_of_dimAtMost (d := 1) dim)))
  intro x hx
  obtain ⟨he, orth⟩ := (singular_linearPullback_iff L F x).mp hx
  by_cases zero : gradientAt F (L x) = 0
  · exact Or.inl ⟨⟨he, fun i ↦ congrFun zero i⟩, ⟨x, rfl⟩⟩
  · refine Or.inr ⟨?_, he, zero, ⟨x, rfl⟩, orth⟩
    intro hz
    apply zero
    funext i
    rw [hz]
    change eval 0 (pderiv i F) = 0
    rw [eval_zero, constantCoeff_eq]
    exact (show (pderiv i F).IsHomogeneous 2 from cubic.pderiv).coeff_eq_zero (by simp)

/-- Uniform count on Gr(4,6) for the actual restricted cubic to have
positive-dimensional projective singular locus, measured by the affine
dimension of its Jacobian zero set in section coordinates. -/
theorem grassmannPositiveSingular_count (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1 : ℝ), ∀ (F : Poly (Alg K) 6) (L : Fin 4 → ℝ),
      F.IsHomogeneous 3 → F ≠ 0 → dimAtMost (singularCone F) 3 → 1 ≤ L 0 → (∀ i, L 0 ≤ L i) →
      CardBound {U : Submodule K (Vec K 6) | (∃ f : Vec (Alg K) 4 →ₗ[Alg K] Vec (Alg K) 6,
        Function.Injective f ∧ LinearMap.range f = baseSpace U ∧ ¬ dimAtMost (singularCone (linearPullback f F)) 1) ∧
        ∃ z : Fin 4 → Vec K 6, LinearIndependent K z ∧ Submodule.span K (Set.range z) = U ∧
          ∀ i, z i ∈ integralBox K 6 (L i)} (C * (∏ i, L i) ^ 5 * L 0 ^ 2) := by
  obtain ⟨A, ha, sing⟩ := grassmannSingularCurve_count K
  obtain ⟨D, hd, tang⟩ := grassmannTangentCurve_count K
  refine ⟨A+D, by linarith, ?_⟩
  intro F L cubic hn hdim hL small
  let frame (U : Submodule K (Vec K 6)) := ∃ z : Fin 4 → Vec K 6, LinearIndependent K z ∧
    Submodule.span K (Set.range z) = U ∧ ∀ i, z i ∈ integralBox K 6 (L i)
  let S := {U | (¬ dimAtMost (singularCone F ∩ (baseSpace U : Set _)) 1) ∧ frame U}
  let T := {U | (¬ dimAtMost (smoothTangencies F (baseSpace U)) 1) ∧ frame U}
  let V := {U | (∃ f : Vec (Alg K) 4 →ₗ[Alg K] Vec (Alg K) 6, Function.Injective f ∧
    LinearMap.range f = baseSpace U ∧ ¬ dimAtMost (singularCone (linearPullback f F)) 1) ∧ frame U}
  have sub : V ⊆ S ∪ T := by
    rintro U ⟨⟨f, inj, eq, bad⟩, hz⟩
    have h := positiveSingularSection_alternative f inj cubic bad
    rw [eq] at h
    exact h.elim (fun h ↦ Or.inl ⟨h, hz⟩) (fun h ↦ Or.inr ⟨h, hz⟩)
  have hS := sing F L cubic.totalDegree_le hdim hL small
  have hT := tang F L hn cubic.totalDegree_le hL small
  have fin : (S ∪ T).Finite := hS.1.union hT.1
  refine ⟨fin.subset sub, ?_⟩
  have card := (Set.ncard_le_ncard sub fin).trans (Set.ncard_union_le S T)
  calc (V.ncard : ℝ) ≤ S.ncard + T.ncard := by exact_mod_cast card
    _ ≤ A * (∏ i, L i)^5 * L 0^2 + D * (∏ i, L i)^5 * L 0^2 := add_le_add hS.2 hT.2
    _ = _ := by ring

end DimensionGrowth
