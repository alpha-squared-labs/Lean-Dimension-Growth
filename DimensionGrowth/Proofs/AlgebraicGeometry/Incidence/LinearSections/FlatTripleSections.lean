/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GaussFlatLocus
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Counting sections through flat smooth points of a cubic fourfold.
The affine point lies in a proper cut of dimension at most four, with
at most three dimensions of section flags above it. All nonzero
multiples of a marked vector give the same section, leaving dimension
at most six on the Grassmann chart. -/

public noncomputable section
open MvPolynomial
open scoped BigOperators Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

theorem puncturedLine_positiveDim [Infinite k] (S : Set (Vec k n)) (x : Vec k n)
    (i : Fin n) (hi : x i ≠ 0) (line : ∀ a : k, a ≠ 0 → a • x ∈ S) : ¬ dimAtMost S 0 := by
  intro dim
  obtain ⟨P, np, vanish⟩ := coordinate_equation_of_dimension S dim (by decide : 0 < 1) (fun _ ↦ i)
  apply (mul_ne_zero np (X_ne_zero (0 : Fin 1)))
  apply MvPolynomial.funext
  intro z
  rw [map_mul, eval_X, map_zero]
  by_cases hz : z 0 = 0
  · rw [hz, mul_zero]
  let a := z 0 / x i
  have eq : (a • x) ∘ (fun _ : Fin 1 ↦ i) = z := by
    funext t
    rw [Subsingleton.elim t 0]
    exact div_mul_cancel₀ _ hi
  exact mul_eq_zero_of_left (eq ▸ vanish _ (line a (div_ne_zero hz hi))) _

theorem cubicGradient_smul {F : Poly k n} (hom : F.IsHomogeneous 3) (a : k) (x : Vec k n) :
    gradientAt F (a • x) = a^2 • gradientAt F x := by
  funext i
  exact (show (pderiv i F).IsHomogeneous 2 from hom.pderiv).eval_smul a x

private theorem flatTangent_smul {F : Poly k n} (hom : F.IsHomogeneous 3) (x : Vec k n)
    (flat : ∀ v, dot v (gradientAt F x) = 0 → eval v (polar F x) = 0) (a : k) (ha : a ≠ 0) :
    ∀ v, dot v (gradientAt F (a • x)) = 0 → eval v (polar F (a • x)) = 0 := by
  intro v hv
  rw [cubicGradient_smul hom] at hv
  change v ⬝ᵥ (a^2 • gradientAt F x) = 0 at hv
  rw [dotProduct_smul, smul_eq_mul] at hv
  have eq : polar F (a • x) = a • polar F x := by simp only [polar, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
  rw [eq, smul_eq_C_mul, map_mul, eval_C, flat _ ((mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ ha)), mul_zero]

variable {s : ℕ}

private def cutTangentChart (F P : Poly k n) (e : Fin 4 ⊕ Fin s ≃ Fin n) (i j : Fin n) : Chart k ((4*s)+n) :=
  (tangentChart F e i j).meet ⟨[rename (Fin.natAdd (4*s)) P], []⟩

private theorem cutTangentChart_mem (F P : Poly k n) (e : Fin 4 ⊕ Fin s ≃ Fin n) (i j : Fin n)
    (W : Vec k (4*s)) (x : Vec k n) : Fin.append W x ∈ (cutTangentChart F P e i j).carrier ↔
    (x ∈ chartSection e W ∧ eval x F = 0 ∧ chartInHyperplane e W (gradientAt F x) ∧
      x i ≠ 0 ∧ gradientAt F x j ≠ 0) ∧ eval x P = 0 := by
  rw [cutTangentChart, Chart.meet_mem, tangentChart_mem]
  simp [Chart.carrier, eval_rename, Function.comp_def]

private theorem cutTangentChart_bounded {F P : Poly k n} (deg : F.totalDegree ≤ 3) (test : P.totalDegree ≤ 5)
    (e : Fin 4 ⊕ Fin s ≃ Fin n) (i j : Fin n) : (cutTangentChart F P e i j).bounded (s+2+7+5) := by
  apply Chart.bounded_meet (tangentChart_bounded deg e i j) ?_
  refine ⟨by simp, ?_⟩
  intro f hf
  obtain rfl := List.mem_singleton.mp (by simpa using hf)
  exact (totalDegree_rename_le ..).trans test

private theorem cutTangentChart_dimension [IsAlgClosed k] {F P : Poly k (n+2)} (irr : Irreducible F)
    (deg : F.totalDegree ≤ 3) (test : P.totalDegree ≤ 5) (proper : ¬ F ∣ P)
    (e : Fin 4 ⊕ Fin (s+1) ≃ Fin (n+2)) (i j : Fin (n+2)) : dimAtMost (cutTangentChart F P e i j).carrier ((n+3*s:ℕ):ℤ) := by
  let S := {x | eval x F = 0 ∧ eval x P = 0}
  have point : dimAtMost S (n:ℤ) := by
    rcases S.eq_empty_or_nonempty with empty | nonempty
    · exact Or.inl empty
    obtain ⟨d, dim, le⟩ := properIntersection_dimension F P irr proper S nonempty (fun _ h ↦ h.1) (fun _ h ↦ h.2)
    exact Or.inr ⟨d, dim, by omega⟩
  apply incidence_dimension_over_tail (m := 4*(s+1)) (n := n+2) (d := n) (e := 3*s) _
    ⟨_, Chart.complexity_carrier (cutTangentChart_bounded deg test e i j)⟩ S point
  · intro z hz
    have eq : Fin.append (z ∘ Fin.castAdd (n+2)) (z ∘ Fin.natAdd (4*(s+1))) = z := Fin.append_castAdd_natAdd
    have h := (cutTangentChart_mem F P e i j _ _).mp (eq.symm ▸ hz)
    exact ⟨h.1.2.1, h.2⟩
  · intro x
    let Z := {W : Vec k (4*(s+1)) | Fin.append W x ∈ (cutTangentChart F P e i j).carrier}
    rcases Z.eq_empty_or_nonempty with empty | ⟨W, hW⟩
    · exact Or.inl empty
    have h := ((cutTangentChart_mem F P e i j W x).mp hW).1
    have nx : x ≠ 0 := fun eq ↦ h.2.2.2.1 (congrFun eq i)
    have ng : gradientAt F x ≠ 0 := fun eq ↦ h.2.2.2.2 (congrFun eq j)
    apply dimAtMost_subset _ (grassmannFlag_dimension e x (gradientAt F x) nx ng)
    intro w hw
    have h := ((cutTangentChart_mem F P e i j w x).mp hw).1
    exact ⟨h.1, h.2.2.1⟩

/-- Tangent sections through a flat smooth point, with no choice of
projective representative or of a field of definition for the point. -/
theorem flatTripleSection_chartCover (n s : ℕ) (dim : 4+(s+1)=n+2) : ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (F : Poly k (n+2)) (e : Fin 4 ⊕ Fin (s+1) ≃ Fin (n+2)), F.IsHomogeneous 3 → Irreducible F → 2 ≤ effective F →
    ∃ Y : Set (Vec k (4*(s+1))), complexity Y b ∧ dimAtMost Y ((4*(s+1)-2:ℕ):ℤ) ∧ ∀ W x, x ≠ 0 → eval x F = 0 →
      gradientAt F x ≠ 0 → x ∈ chartSection e W → chartInHyperplane e W (gradientAt F x) →
      (∀ v, dot v (gradientAt F x) = 0 → eval v (polar F x) = 0) → W ∈ Y := by
  classical
  let h := 4*(s+1)
  let N := n+2
  obtain ⟨c, cover⟩ := largeFibreCover h N (h+N+(s+1+2+7+5)+1) (h-2) 0
  refine ⟨h + (N*N)*c, ?_⟩
  intro k _ _ _ F e hom irr essential
  obtain ⟨l, u, proper⟩ := cubicNonflatCertificate hom irr essential
  let P := tangentPolarTest F l (quadraticGridPoint u)
  have deg : P.totalDegree ≤ 5 := tangentPolarTest_degree hom.totalDegree_le l _
  let ij (a : Fin (N*N)) := finProdFinEquiv.symm a
  let U (a : Fin (N*N)) := cutTangentChart F P e (ij a).1 (ij a).2
  choose Y cz dim sub using fun a ↦ cover k (U a).carrier
    (Chart.complexity_carrier (cutTangentChart_bounded hom.totalDegree_le deg e _ _))
    (by
      rw [show h-2+(0+1) = n+3*s by dsimp only [h]; omega]; exact cutTangentChart_dimension irr hom.totalDegree_le deg proper e _ _)
  refine ⟨⋃ a, Y a, complexity_iUnion_fin Y cz, dimAtMost_iUnion_fin Y dim, ?_⟩
  intro W x nx on smooth mem hyp flat
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra! h; exact nx (funext h)
  obtain ⟨j, hj⟩ : ∃ j, gradientAt F x j ≠ 0 := by by_contra! h; exact smooth (funext h)
  apply Set.mem_iUnion.mpr
  refine ⟨finProdFinEquiv (i,j), sub _ ?_⟩
  change ¬ dimAtMost {v | Fin.append W v ∈ (U (finProdFinEquiv (i,j))).carrier} 0
  apply puncturedLine_positiveDim _ x i hi
  intro t ht
  simp only [U, ij, Equiv.symm_apply_apply, Set.mem_ofPred_eq]
  apply (cutTangentChart_mem ..).mpr
  have scaled : t • x ∈ chartSection e W := by
    rw [← chartSectionMap_range] at mem ⊢
    exact Submodule.smul_mem _ t mem
  have tang : chartInHyperplane e W (gradientAt F (t • x)) := by
    apply (chartInHyperplane_iff ..).mpr
    intro y hy
    rw [cubicGradient_smul hom]
    change y ⬝ᵥ (t^2 • gradientAt F x) = 0
    rw [dotProduct_smul, show y ⬝ᵥ gradientAt F x = 0 from (chartInHyperplane_iff ..).mp hyp y hy, smul_zero]
  refine ⟨⟨scaled, by rw [hom.eval_smul, on, mul_zero], tang, mul_ne_zero ht hi, ?_⟩, ?_⟩
  · rw [cubicGradient_smul hom]
    exact mul_ne_zero (pow_ne_zero _ ht) hj
  · rw [show P = tangentPolarTest F l _ from rfl, tangentPolarTest_value]
    exact flatTangent_smul hom x flat t ht _ (tangentDirection_orthogonal _ l _)

theorem flatTripleChartCover : ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (F : Poly k 6) (e : Fin 4 ⊕ Fin 2 ≃ Fin 6), F.IsHomogeneous 3 → Irreducible F → 2 ≤ effective F →
    ∃ Y : Set (Vec k 8), complexity Y b ∧ dimAtMost Y 6 ∧ ∀ W x, x ≠ 0 → eval x F = 0 →
      gradientAt F x ≠ 0 → x ∈ chartSection e W → chartInHyperplane e W (gradientAt F x) →
      (∀ v, dot v (gradientAt F x) = 0 → eval v (polar F x) = 0) → W ∈ Y := flatTripleSection_chartCover 4 1 rfl

theorem grassmannFlatTriple_count (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1 : ℝ), ∀ (F : Poly (Alg K) 6) (L : Fin 4 → ℝ), F.IsHomogeneous 3 → Irreducible F →
      2 ≤ effective F → 1 ≤ L 0 → (∀ i, L 0 ≤ L i) →
      CardBound {U : Submodule K (Vec K 6) | (∃ f : Vec (Alg K) 4 →ₗ[Alg K] Vec (Alg K) 6,
        Function.Injective f ∧ LinearMap.range f = baseSpace U ∧ ∃ w ≠ 0,
          pointOrderAtLeast (linearPullback f F) w 3 ∧ gradientAt F (f w) ≠ 0 ∧
          ∀ v, dot v (gradientAt F (f w)) = 0 → eval v (polar F (f w)) = 0) ∧
        ∃ z : Fin 4 → Vec K 6, LinearIndependent K z ∧ Submodule.span K (Set.range z) = U ∧
          ∀ i, z i ∈ integralBox K 6 (L i)} (C * (∏ i, L i)^5 * L 0^2) := by
  obtain ⟨b, cover⟩ := flatTripleChartCover
  obtain ⟨C, hc, count⟩ := grassmannChart_count K b 3 2 5 rfl
  refine ⟨C, hc, ?_⟩
  intro F L hom irr effective hL small
  choose Y comp dim sub using fun e ↦ cover (Alg K) F e hom irr effective
  have pos : L 0 ≠ 0 := by linarith
  rw [show C * (∏ i, L i)^5 * L 0^2 = C * (∏ i, L i)^5 * L 0^4 / L 0^2 by field_simp]
  refine count _ Y 2 L (by decide) hL small (fun e ↦ ⟨comp e, dim e⟩) ?_ ?_
  · exact fun _ h ↦ h.2
  rintro z _ ⟨⟨f, inj, range, w, nw, triple, smooth, flat⟩, _⟩ e hp
  have double : pointOrderAtLeast (linearPullback f F) w 2 :=
    Ideal.pow_le_pow_right (by decide : 2 ≤ 3) triple
  have orth := (singular_linearPullback_iff f F w).mp ((pointOrder_two_iff_singular ..).mp double)
  have mem : f w ∈ LinearMap.range f := ⟨w, rfl⟩
  rw [range] at orth mem
  exact sub e _ (f w) ((map_ne_zero_iff f inj).mpr nw) orth.1 smooth
    (baseSpace_subset_chartSection e z hp mem) (chartInHyperplane_of_baseSpace e z hp _ orth.2) flat

end DimensionGrowth
