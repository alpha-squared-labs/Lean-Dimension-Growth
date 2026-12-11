/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ContainedSections
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints

/-! The original double-point branch of the cubic fourfold count. On the singular
cone the point varies in dimension at most three. For each nonzero
polar, at most three dimensions of sections through the point are
contained in its quadric. A fixed finite list of tests makes the
complexity bound uniform in the cubic. -/

public noncomputable section
open MvPolynomial
open scoped BigOperators
namespace DimensionGrowth

variable {k : Type} [Field k]

variable {s n : ℕ}

private def ambientTest (F : Poly k n) (u : Fin n → Fin 3) : Poly k ((4*s)+n) :=
  ∑ i, X (i.natAdd (4*s)) * C (eval (quadraticGridPoint u) (pderiv i F))

private theorem ambientTest_value (F : Poly k n) (u : Fin n → Fin 3)
    (W : Vec k (4*s)) (x : Vec k n) :
    eval (Fin.append W x) (ambientTest F u) = eval (quadraticGridPoint u) (polar F x) := by
  simp only [ambientTest, polar, smul_eq_C_mul, map_sum, map_mul, eval_X, Fin.append_right, eval_C]

private def doubleChart (F : Poly k n) (e : Fin 4 ⊕ Fin s ≃ Fin n) (u : Fin n → Fin 3) :
    Chart k ((4*s)+n) :=
  ((singularChart F).pullCoordinates (Fin.natAdd (4*s))).meet <|
    (pointIncidenceChart e (Fin.castAdd n) (Fin.natAdd (4*s))).meet
      ((polarSectionChart F e).meet ⟨[], [ambientTest F u]⟩)

private theorem doubleChart_mem [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (e : Fin 4 ⊕ Fin s ≃ Fin n) (u : Fin n → Fin 3) (W : Vec k (4*s)) (x : Vec k n) :
    Fin.append W x ∈ (doubleChart F e u).carrier ↔
      x ∈ singularCone F ∧ x ∈ chartSection e W ∧
      (∀ y ∈ chartSection e W, eval y (polar F x) = 0) ∧ eval (quadraticGridPoint u) (polar F x) ≠ 0 := by
  rw [doubleChart, Chart.meet_mem, Chart.meet_mem, Chart.meet_mem, Chart.pullCoordinates_mem,
    pointIncidenceChart_mem, singularChart_carrier, polarSectionChart_mem hom]
  simp only [Chart.carrier, Set.mem_ofPred_eq,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, true_and, and_true,
    ambientTest_value, Function.comp_def, Fin.append_left, Fin.append_right]

private theorem doubleChart_bounded {F : Poly k n} (hd : F.totalDegree ≤ 3)
    (e : Fin 4 ⊕ Fin s ≃ Fin n) (u : Fin n → Fin 3) :
    (doubleChart F e u).bounded (max (n+1) 3+((s+2)+(3^4+1))) := by
  apply Chart.bounded_meet (Chart.bounded_pullCoordinates (singularChart_bounded_general hd) _)
    (Chart.bounded_meet (pointIncidenceChart_bounded ..) (Chart.bounded_meet (polarSectionChart_bounded hd e) ?_))
  refine ⟨by simp, ?_⟩
  intro f hf
  obtain rfl := List.mem_singleton.mp hf
  exact totalDegree_finsetSum_le fun _ _ ↦ (totalDegree_mul ..).trans (by simp)

private theorem doubleChart_dimension [IsAlgClosed k] [CharZero k] {F : Poly k n}
    (hom : F.IsHomogeneous 3) (hd : dimAtMost (singularCone F) ((s+2:ℕ):ℤ))
    (e : Fin 4 ⊕ Fin (s+1) ≃ Fin n) (u : Fin n → Fin 3) :
    dimAtMost (doubleChart F e u).carrier ((s+2+(s+(s+s)):ℕ):ℤ) := by
  apply incidence_dimension_over_tail (m := 4*(s+1)) (n := n) (d := s+2) (e := s+(s+s)) _
    ⟨_, Chart.complexity_carrier (doubleChart_bounded hom.totalDegree_le e u)⟩ _ hd
  · intro z hz
    have eq : Fin.append (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd (4*(s+1))) = z := Fin.append_castAdd_natAdd
    exact ((doubleChart_mem hom e u _ _).mp (eq.symm ▸ hz)).1
  · intro x
    let S := {W : Vec k (4*(s+1)) | Fin.append W x ∈ (doubleChart F e u).carrier}
    rcases S.eq_empty_or_nonempty with empty | ⟨W, hW⟩
    · exact Or.inl empty
    have h := ((doubleChart_mem hom e u W x).mp hW).2.2.2
    have hn : polar F x ≠ 0 := fun zero ↦ h (by rw [zero, map_zero])
    have nx : x ≠ 0 := by rintro rfl; exact hn (by simp [polar])
    apply dimAtMost_subset _ (containedSection_dimension_general e x nx _ hn)
    intro w hw
    have hs := (doubleChart_mem hom e u w x).mp hw
    exact ⟨hs.2.1, hs.2.2.1⟩

/-- Uniform bounded-complexity cover for sections through a singular
point whose nonzero ambient polar vanishes on the entire section. -/
theorem doublePointSection_chartCover (n s : ℕ) : ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (F : Poly k n) (e : Fin 4 ⊕ Fin (s+1) ≃ Fin n), F.IsHomogeneous 3 → dimAtMost (singularCone F) ((s+2:ℕ):ℤ) →
    ∃ Y : Set (Vec k (4*(s+1))), complexity Y b ∧ dimAtMost Y ((4*(s+1)-2:ℕ):ℤ) ∧ ∀ W x, x ∈ singularCone F →
      polar F x ≠ 0 → x ∈ chartSection e W → (∀ y ∈ chartSection e W, eval y (polar F x) = 0) → W ∈ Y := by
  classical
  let A := Fin n → Fin 3
  let ord := Fintype.equivFin A
  let N := 4*(s+1)
  let first := Fin.castAdd n (n := N)
  obtain ⟨c, proj⟩ := uniform_coordinate_chart_projection (max (n+1) 3+((s+1+2)+(3^4+1))) (N+n) N first
  refine ⟨N + Fintype.card A * c, ?_⟩
  intro k _ _ _ F e hom hd
  let V (i : Fin (Fintype.card A)) :=
    (fun z : Vec k (N+n) ↦ z ∘ first) '' (doubleChart F e (ord.symm i)).carrier
  have dim (i) : dimAtMost (V i) ((4*(s+1)-2:ℕ):ℤ) := by
    rw [show 4*(s+1)-2 = s+2+(s+(s+s)) by omega]
    exact coordinateImage_dimAtMost (doubleChart_dimension hom hd e (ord.symm i)) first
  refine ⟨⋃ i, V i, complexity_iUnion_fin V (fun i ↦ proj k _ (doubleChart_bounded hom.totalDegree_le e _)),
    dimAtMost_iUnion_fin V dim, ?_⟩
  intro W x sing hn inW vanish
  obtain ⟨u, hu⟩ := boundedQuadraticValue _ hn (cubicPolar_homogeneous hom x).totalDegree_le
  apply Set.mem_iUnion.mpr
  refine ⟨ord u, Fin.append W x, ?_, funext fun j ↦ Fin.append_left ..⟩
  rw [Equiv.symm_apply_apply]
  exact (doubleChart_mem hom e u W x).mpr ⟨sing, inW, vanish, hu⟩

theorem doublePointChartCover : ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (F : Poly k 6) (e : Fin 4 ⊕ Fin 2 ≃ Fin 6), F.IsHomogeneous 3 → dimAtMost (singularCone F) 3 →
    ∃ Y : Set (Vec k 8), complexity Y b ∧ dimAtMost Y 6 ∧ ∀ W x, x ∈ singularCone F →
      polar F x ≠ 0 → x ∈ chartSection e W → (∀ y ∈ chartSection e W, eval y (polar F x) = 0) → W ∈ Y := doublePointSection_chartCover 6 1

/-- Over each fixed number field the sections with a triple point
above an ambient point of multiplicity exactly two satisfy the
codimension-two frame estimate of the cubic fourfold count. The constant is uniform
in the cubic, the point, and the four row widths. -/
theorem grassmannDoublePoint_count (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1 : ℝ), ∀ (F : Poly (Alg K) 6) (L : Fin 4 → ℝ), F.IsHomogeneous 3 →
      dimAtMost (singularCone F) 3 → 1 ≤ L 0 → (∀ i, L 0 ≤ L i) →
      CardBound {U : Submodule K (Vec K 6) | (∃ f : Vec (Alg K) 4 →ₗ[Alg K] Vec (Alg K) 6,
        Function.Injective f ∧ LinearMap.range f = baseSpace U ∧ ∃ w,
          pointOrderAtLeast (linearPullback f F) w 3 ∧ pointOrderAtLeast F (f w) 2 ∧
          ¬ pointOrderAtLeast F (f w) 3) ∧ ∃ z : Fin 4 → Vec K 6, LinearIndependent K z ∧
        Submodule.span K (Set.range z) = U ∧ ∀ i, z i ∈ integralBox K 6 (L i)}
        (C * (∏ i, L i)^5 * L 0^2) := by
  classical
  obtain ⟨b, cover⟩ := doublePointChartCover
  obtain ⟨C, hc, count⟩ := grassmannChart_count K b 3 2 5 rfl
  refine ⟨C, hc, ?_⟩
  intro F L hom hd hL small
  choose Y comp dim sub using fun e ↦ cover (Alg K) F e hom hd
  have pos : L 0 ≠ 0 := by linarith
  rw [show C * (∏ i, L i)^5 * L 0^2 = C * (∏ i, L i)^5 * L 0^4 / L 0^2 by field_simp]
  refine count _ Y 2 L (by decide) hL small (fun e ↦ ⟨comp e, dim e⟩) ?_ ?_
  · exact fun _ h ↦ h.2
  rintro z _ ⟨⟨f, _, range, w, triple, double, nt⟩, _⟩ e hp
  have on := (sectionTriplePoint_iff_sectionVertex f hom w).mp triple
  rw [range] at on
  have nz : polar F (f w) ≠ 0 := fun zero ↦ nt ((cubicTriplePoint_iff_vertex hom _).mpr zero)
  have chart := baseSpace_eq_chartSection e z hp
  exact sub e _ (f w) ((pointOrder_two_iff_singular ..).mp double) nz (chart.le on.1)
    (fun y hy ↦ on.2 y (chart.ge hy))

end DimensionGrowth
