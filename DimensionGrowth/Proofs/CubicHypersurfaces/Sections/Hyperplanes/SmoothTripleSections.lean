/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentSectionDimension
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints

/-! Smooth ambient points where the section has a triple point and the
second fundamental form is nonzero. In each of three independent rows,
membership in the tangent hyperplane and the proper polar cut impose
two conditions. The resulting chart cover is uniform in the cubic. -/

public noncomputable section
open MvPolynomial
open scoped BigOperators
namespace DimensionGrowth

variable {k : Type} [Field k]

variable {s n : ℕ}

private def nonflatChart (F : Poly k n) (e : Fin 4 ⊕ Fin s ≃ Fin n)
    (i j : Fin n) (u : Fin n → Fin 3) : Chart k ((4*s)+n) :=
  (tangentChart F e i j).meet ((polarSectionChart F e).meet
    ⟨[], [rename (Fin.natAdd (4*s)) (tangentPolarTest F j (quadraticGridPoint u))]⟩)

private theorem nonflatChart_mem [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (e : Fin 4 ⊕ Fin s ≃ Fin n) (i j : Fin n) (u : Fin n → Fin 3) (W : Vec k (4*s)) (x : Vec k n) :
    Fin.append W x ∈ (nonflatChart F e i j u).carrier ↔
    (x ∈ chartSection e W ∧ eval x F = 0 ∧ chartInHyperplane e W (gradientAt F x) ∧
      x i ≠ 0 ∧ gradientAt F x j ≠ 0) ∧ (∀ y ∈ chartSection e W, eval y (polar F x) = 0) ∧
      eval (tangentDirectionMap (gradientAt F x) j (quadraticGridPoint u)) (polar F x) ≠ 0 := by
  rw [nonflatChart, Chart.meet_mem, Chart.meet_mem, tangentChart_mem, polarSectionChart_mem hom]
  simp only [Chart.carrier, Set.mem_ofPred_eq, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, true_and, and_true, eval_rename, Function.comp_def, Fin.append_right, tangentPolarTest_value]

private theorem nonflatChart_bounded {F : Poly k n} (hd : F.totalDegree ≤ 3)
    (e : Fin 4 ⊕ Fin s ≃ Fin n) (i j : Fin n) (u : Fin n → Fin 3) :
    (nonflatChart F e i j u).bounded (s+2+7+(3^4+5)) := by
  apply Chart.bounded_meet (tangentChart_bounded hd e i j) (Chart.bounded_meet (polarSectionChart_bounded hd e) ?_)
  refine ⟨by simp, ?_⟩
  intro f hf
  obtain rfl := List.mem_singleton.mp hf
  exact (totalDegree_rename_le ..).trans (tangentPolarTest_degree hd j _)

private theorem nonflatChart_dimension [IsAlgClosed k] [CharZero k] {F : Poly k (n+1)}
    (hom : F.IsHomogeneous 3) (nf : F ≠ 0) (e : Fin 4 ⊕ Fin (s+2) ≃ Fin (n+1))
    (i j : Fin (n+1)) (u : Fin (n+1) → Fin 3) : dimAtMost (nonflatChart F e i j u).carrier ((n+(s+(s+s)):ℕ):ℤ) := by
  apply incidence_dimension_over_tail (m := 4*(s+2)) (n := n+1) (d := n) (e := s+(s+s)) _
    ⟨_, Chart.complexity_carrier (nonflatChart_bounded hom.totalDegree_le e i j u)⟩ _
    (hypersurface_dimAtMost (d := n) nf)
  · intro z hz
    have eq : Fin.append (z ∘ Fin.castAdd (n+1)) (z ∘ Fin.natAdd (4*(s+2))) = z := Fin.append_castAdd_natAdd
    exact ((nonflatChart_mem hom e i j u _ _).mp (eq.symm ▸ hz)).1.2.1
  · intro x
    let S := {W : Vec k (4*(s+2)) | Fin.append W x ∈ (nonflatChart F e i j u).carrier}
    rcases S.eq_empty_or_nonempty with empty | ⟨W, hW⟩
    · exact Or.inl empty
    have hx := (nonflatChart_mem hom e i j u W x).mp hW
    have ng : gradientAt F x ≠ 0 := fun eq ↦ hx.1.2.2.2.2 (congrFun eq j)
    have nx : x ≠ 0 := fun eq ↦ hx.1.2.2.2.1 (congrFun eq i)
    apply dimAtMost_subset _ (tangentContainedSection_dimension e x (gradientAt F x) nx ng (polar F x)
      ⟨_,tangentDirection_orthogonal _ j _,hx.2.2⟩)
    intro V hV
    have h := (nonflatChart_mem hom e i j u V x).mp hV
    exact ⟨h.1.1,h.1.2.2.1,h.2.1⟩

/-- Original Grassmann charts with a marked smooth section vertex at
which the ambient quadratic polar is nonzero on the tangent hyperplane. -/
theorem nonflatTripleSection_chartCover (n s : ℕ) (dim : 4+(s+2)=n+1) : ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (F : Poly k (n+1)) (e : Fin 4 ⊕ Fin (s+2) ≃ Fin (n+1)), F.IsHomogeneous 3 → F ≠ 0 →
    ∃ Y : Set (Vec k (4*(s+2))), complexity Y b ∧ dimAtMost Y ((4*(s+2)-3:ℕ):ℤ) ∧ ∀ W x, x ≠ 0 → eval x F = 0 →
      gradientAt F x ≠ 0 → x ∈ chartSection e W → chartInHyperplane e W (gradientAt F x) →
      (∀ y ∈ chartSection e W, eval y (polar F x) = 0) →
      (∃ v, dot v (gradientAt F x) = 0 ∧ eval v (polar F x) ≠ 0) → W ∈ Y := by
  classical
  let A := Fin (n+1) × Fin (n+1) × (Fin (n+1) → Fin 3)
  let ord := Fintype.equivFin A
  let h := 4*(s+2)
  let first := Fin.castAdd (n+1) (n := h)
  obtain ⟨c, proj⟩ := uniform_coordinate_chart_projection (s+2+2+7+(3^4+5)) (h+(n+1)) h first
  refine ⟨h + Fintype.card A * c, ?_⟩
  intro k _ _ _ F e hom nf
  let U (a : A) := nonflatChart F e a.1 a.2.1 a.2.2
  let V (i : Fin (Fintype.card A)) := (fun z : Vec k (h+(n+1)) ↦ z ∘ first) '' (U (ord.symm i)).carrier
  have budget : 4*(s+2)-3 = n+(s+(s+s)) := by omega
  rw [budget]
  refine ⟨⋃ i, V i, complexity_iUnion_fin V (fun i ↦ proj k _ (nonflatChart_bounded hom.totalDegree_le e _ _ _)),
    dimAtMost_iUnion_fin V (fun i ↦ coordinateImage_dimAtMost (nonflatChart_dimension hom nf e _ _ _) first), ?_⟩
  intro W x nx van ng mem tangent on witness
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra! h; exact nx (funext h)
  obtain ⟨j, hj⟩ : ∃ j, gradientAt F x j ≠ 0 := by by_contra! h; exact ng (funext h)
  obtain ⟨u, hu⟩ := (tangentQuadric_tests _ j hj (cubicPolar_homogeneous hom x)).mp witness
  apply Set.mem_iUnion.mpr
  refine ⟨ord (i,j,u), Fin.append W x, ?_, funext fun l ↦ Fin.append_left ..⟩
  rw [Equiv.symm_apply_apply]
  exact (nonflatChart_mem hom e i j u W x).mpr ⟨⟨mem, van, tangent, hi, hj⟩, on, hu⟩

theorem nonflatTripleChartCover : ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (F : Poly k 6) (e : Fin 4 ⊕ Fin 2 ≃ Fin 6), F.IsHomogeneous 3 → F ≠ 0 →
    ∃ Y : Set (Vec k 8), complexity Y b ∧ dimAtMost Y 5 ∧ ∀ W x, x ≠ 0 → eval x F = 0 →
      gradientAt F x ≠ 0 → x ∈ chartSection e W → chartInHyperplane e W (gradientAt F x) →
      (∀ y ∈ chartSection e W, eval y (polar F x) = 0) →
      (∃ v, dot v (gradientAt F x) = 0 ∧ eval v (polar F x) ≠ 0) → W ∈ Y := nonflatTripleSection_chartCover 5 0 rfl

/-- The count for an actual triple point of the restricted cubic above
a smooth ambient point with nonzero second fundamental form. -/
theorem grassmannNonflatTriple_count (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1 : ℝ), ∀ (F : Poly (Alg K) 6) (L : Fin 4 → ℝ), F.IsHomogeneous 3 → F ≠ 0 →
      1 ≤ L 0 → (∀ i, L 0 ≤ L i) →
      CardBound {U : Submodule K (Vec K 6) | (∃ f : Vec (Alg K) 4 →ₗ[Alg K] Vec (Alg K) 6,
        Function.Injective f ∧ LinearMap.range f = baseSpace U ∧ ∃ w ≠ 0,
          pointOrderAtLeast (linearPullback f F) w 3 ∧ gradientAt F (f w) ≠ 0 ∧
          ∃ v, dot v (gradientAt F (f w)) = 0 ∧ eval v (polar F (f w)) ≠ 0) ∧
        ∃ z : Fin 4 → Vec K 6, LinearIndependent K z ∧ Submodule.span K (Set.range z) = U ∧
          ∀ i, z i ∈ integralBox K 6 (L i)} (C * (∏ i, L i)^5 * L 0) := by
  classical
  obtain ⟨b, cover⟩ := nonflatTripleChartCover
  obtain ⟨C, hc, count⟩ := grassmannChart_count K b 3 2 5 rfl
  refine ⟨C, hc, ?_⟩
  intro F L hom nf hL small
  choose Y comp dim sub using fun e ↦ cover (Alg K) F e hom nf
  have pos : L 0 ≠ 0 := by linarith
  rw [show C * (∏ i, L i)^5 * L 0 = C * (∏ i, L i)^5 * L 0^4 / L 0^3 by field_simp]
  refine count _ Y 3 L (by decide) hL small (fun e ↦ ⟨comp e, dim e⟩) ?_ ?_
  · exact fun _ h ↦ h.2
  rintro z _ ⟨⟨f, inj, range, w, nw, triple, smooth, witness⟩, _⟩ e hp
  have nx := (map_ne_zero_iff f inj).mpr nw
  have double : pointOrderAtLeast (linearPullback f F) w 2 :=
    Ideal.pow_le_pow_right (by decide : 2 ≤ 3) triple
  have orth := (singular_linearPullback_iff f F w).mp ((pointOrder_two_iff_singular ..).mp double)
  have on := (sectionTriplePoint_iff_sectionVertex f hom w).mp triple
  rw [range] at on orth
  have chart := baseSpace_eq_chartSection e z hp
  exact sub e _ (f w) nx orth.1 smooth (chart.le on.1) (chartInHyperplane_of_baseSpace e z hp _ orth.2)
    (fun y hy ↦ on.2 y (chart.ge hy)) witness

end DimensionGrowth
