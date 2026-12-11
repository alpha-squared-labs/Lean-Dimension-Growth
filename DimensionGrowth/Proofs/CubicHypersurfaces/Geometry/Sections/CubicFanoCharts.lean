/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.GenericFourfoldPlanes
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedEquations
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.SingularCurveSections
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TangentQuadricSections
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Affine Grassmann charts for the planes of a cubic fourfold
meeting a prescribed principal open. The incidence is cut out by
the point-on-plane equations, 64 cubic restriction tests, and the
single inequation specifying the open. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k]

def cubicPlaneTest (F : Poly k 6) (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (u : Fin 3 → Fin 4) :
    Poly k (9+6) := aeval (sectionTestCoords e (fun i ↦ ((u i).val : k))) F

private theorem cubicPlaneTest_value (F : Poly k 6) (e : Fin 3 ⊕ Fin 3 ≃ Fin 6)
    (u : Fin 3 → Fin 4) (W : Vec k 9) (x : Vec k 6) :
    eval (Fin.append W x) (cubicPlaneTest F e u) = eval (chartSectionMap e W (fun i ↦ ((u i).val : k))) F := by
  change aeval (R := k) (Fin.append W x) (aeval _ F) = _
  rw [comp_aeval_apply, MvPolynomial.aeval_eq_eval]
  exact congrArg (fun y : Vec k 6 ↦ eval y F) (funext (testCoords_value e W x _))

def cubicPlaneIncidence (F G : Poly k 6) (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) : Chart k (9+6) :=
  (pointIncidenceChart e (Fin.castAdd 6) (Fin.natAdd 9)).meet
    ⟨Finset.univ.toList.map (cubicPlaneTest F e), [rename (Fin.natAdd 9) G]⟩

theorem cubicPlaneIncidence_mem [CharZero k] {F : Poly k 6} (hom : F.IsHomogeneous 3)
    (G : Poly k 6) (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) (W : Vec k 9) (x : Vec k 6) :
    Fin.append W x ∈ (cubicPlaneIncidence F G e).carrier ↔ x ∈ chartSection e W ∧
      (∀ y ∈ chartSection e W, eval y F = 0) ∧ eval x G ≠ 0 := by
  have head : Fin.append W x ∘ Fin.castAdd 6 = W := funext (Fin.append_left W x)
  have tail' : Fin.append W x ∘ Fin.natAdd 9 = x := funext (Fin.append_right W x)
  rw [cubicPlaneIncidence, Chart.meet_mem, pointIncidenceChart_mem, head, tail']
  simp only [Chart.carrier, Set.mem_ofPred_eq, List.forall_mem_map, Finset.mem_toList,
    Finset.mem_univ, true_implies, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, eval_rename, tail', cubicPlaneTest_value]
  constructor
  · rintro ⟨mem, grid, nz⟩
    refine ⟨mem, ?_, nz⟩
    have zero : linearPullback (chartSectionMap e W) F = 0 := by
      by_contra nonzero
      obtain ⟨u, ne⟩ := boundedPolynomialValue _ nonzero (homogeneous_linearPullback _ hom).totalDegree_le
      exact ne ((eval_linearPullback _ _ _).trans (grid u))
    intro y hy
    rw [← chartSectionMap_range] at hy
    obtain ⟨v, rfl⟩ := hy
    rw [← eval_linearPullback, zero, map_zero]
  · rintro ⟨mem, van, nz⟩
    exact ⟨mem, fun u ↦ van _ (chartVector_mem e W _), nz⟩

theorem cubicPlaneIncidence_bounded {F G : Poly k 6} (hf : F.totalDegree ≤ 3) {D : ℕ}
    (hg : G.totalDegree ≤ D) (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) :
    (cubicPlaneIncidence F G e).bounded (5+(65+D)) := by
  apply Chart.bounded_meet (pointIncidenceChart_bounded e (Fin.castAdd 6) (Fin.natAdd 9))
  refine ⟨by simp, ?_⟩
  intro P hP
  rcases List.mem_append.mp hP with ht | hg'
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    have h := totalDegree_aeval_le (D := 1) F (fun i _ ↦ testCoords_degree e (fun j ↦ ((u j).val : k)) i)
    exact h.trans (by rw [mul_one]; omega)
  · obtain rfl := List.mem_singleton.mp hg'
    exact (totalDegree_rename_le ..).trans (by omega)

def cubicPlanesMeetingOpen (F G : Poly k 6) (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) : Set (Vec k 9) :=
  {W | (∀ y ∈ chartSection e W, eval y F = 0) ∧ ∃ x ∈ chartSection e W, eval x G ≠ 0}

/-- In the fibre over any plane meeting the open, the three pivot
coordinates range through a dense principal open of affine three-space. -/
theorem cubicPlaneIncidence_largeFibre [CharZero k] {F : Poly k 6} (hom : F.IsHomogeneous 3)
    (G : Poly k 6) (e : Fin 3 ⊕ Fin 3 ≃ Fin 6) :
    cubicPlanesMeetingOpen F G e ⊆ largeFibreLocus (cubicPlaneIncidence F G e).carrier 2 := by
  rintro W ⟨onF, x, hx, nx⟩ small
  let J := chartSectionMap e W
  let Q := linearPullback J G
  have nq : Q ≠ 0 := by
    rw [← chartSectionMap_range] at hx
    obtain ⟨y, rfl⟩ := hx
    intro z
    apply nx
    rw [← eval_linearPullback J, show linearPullback J G = 0 from z, map_zero]
  obtain ⟨P, np, van⟩ := coordinate_equation_of_dimension _ small (by decide : 2 < 3) (e ∘ Sum.inl)
  apply mul_ne_zero np nq
  apply MvPolynomial.funext
  intro y
  rw [map_mul, map_zero]
  by_cases eq : eval y Q = 0
  · rw [eq, mul_zero]
  have openPt : eval (J y) G ≠ 0 := fun hz ↦ eq ((eval_linearPullback J y G).trans hz)
  have inFibre := (cubicPlaneIncidence_mem hom G e W (J y)).mpr ⟨chartVector_mem e W y, onF, openPt⟩
  have head : J y ∘ (e ∘ Sum.inl) = y := by
    funext i
    simp [J, chartSectionMap, chartVector, Function.comp_def]
  exact mul_eq_zero_of_left (head ▸ van _ inFibre) _

/-- On each Grassmann chart the actual family of planes meeting the
good open is constructible of uniformly bounded complexity and has
dimension at most two. The assertion also covers empty families. -/
theorem cubicFourfold_planeParameterCharts :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k 6),
      F.IsHomogeneous 3 → Irreducible F → 5 ≤ effective F → dimAtMost (singularCone F) 3 →
      ∃ (r : ℕ) (G : Poly k 6), 0 < r ∧ r ≤ 6935 ∧ G.IsHomogeneous r ∧ ¬ F ∣ G ∧
        ∀ e : Fin 3 ⊕ Fin 3 ≃ Fin 6, complexity (cubicPlanesMeetingOpen F G e) b ∧
          dimAtMost (cubicPlanesMeetingOpen F G e) 2 := by
  let M := 5+(65+6935)
  obtain ⟨b, projection⟩ := uniform_coordinate_chart_projection M (9+6) 9 (Fin.castAdd 6)
  obtain ⟨_, large⟩ := largeFibreCover 9 6 (15+M+1) 2 2
  refine ⟨b, ?_⟩
  intro k _ _ _ F hom irr rank sing
  obtain ⟨r, G, pos, small, hg, proper, fibres⟩ := cubicFourfold_genericPlanes hom irr rank sing
  refine ⟨r, G, pos, small, hg, proper, fun e ↦ ?_⟩
  let I := cubicPlaneIncidence F G e
  have bounded : I.bounded M := cubicPlaneIncidence_bounded hom.totalDegree_le (hg.totalDegree_le.trans small) e
  have proj : (fun z : Vec k (9+6) ↦ z ∘ Fin.castAdd 6) '' I.carrier = cubicPlanesMeetingOpen F G e := by
    ext W
    constructor
    · rintro ⟨z, hz, rfl⟩
      have mem := (cubicPlaneIncidence_mem hom G e _ _).mp
        (show Fin.append (z ∘ Fin.castAdd 6) (z ∘ Fin.natAdd 9) ∈ I.carrier from Fin.append_castAdd_natAdd.symm ▸ hz)
      exact ⟨mem.2.1, _, mem.1, mem.2.2⟩
    · rintro ⟨onF, x, hx, nx⟩
      exact ⟨Fin.append W x, (cubicPlaneIncidence_mem hom G e W x).mpr ⟨hx, onF, nx⟩, funext (Fin.append_left W x)⟩
  have cx := Chart.complexity_carrier bounded
  have dim : dimAtMost I.carrier 5 := by
    apply incidence_dimension_over_tail (d := 5) (e := 0) _ ⟨_, cx⟩ _ (hypersurface_dimAtMost irr.ne_zero)
    · intro z hz
      have mem := (cubicPlaneIncidence_mem hom G e _ _).mp
        (show Fin.append (z ∘ Fin.castAdd 6) (z ∘ Fin.natAdd 9) ∈ I.carrier from Fin.append_castAdd_natAdd.symm ▸ hz)
      exact mem.2.1 _ mem.1
    · intro x
      let S := {W : Vec k 9 | Fin.append W x ∈ I.carrier}
      rcases S.eq_empty_or_nonempty with empty | ⟨W, hw⟩
      · exact Or.inl empty
      have mem := (cubicPlaneIncidence_mem hom G e W x).mp hw
      have finite := (fibres x (mem.2.1 x mem.1) mem.2.2).1
      let space (V : Vec k 9) := LinearMap.range (chartSectionMap e V)
      have inj : Function.Injective space := fun A B eq ↦ chartSection_injective e (by
        rw [← chartSectionMap_range, ← chartSectionMap_range]
        exact congrArg (fun U : Submodule k (Vec k 6) ↦ (U : Set (Vec k 6))) eq)
      apply dimAtMost_zero_of_finite
      refine Set.Finite.of_injOn (t := fourfoldPlanesThrough F x) (f := space) ?_ inj.injOn finite
      intro V hv
      have m := (cubicPlaneIncidence_mem hom G e V x).mp hv
      have rr := (LinearMap.finrank_range_of_inj (chartSectionMap_injective e V)).trans (finrank_fin_fun k)
      exact ⟨rr, (chartSectionMap_range e V).ge m.1, fun y hy ↦ m.2.1 y ((chartSectionMap_range e V).le hy)⟩
  obtain ⟨Y, _, yd, sub⟩ := large k I.carrier cx dim
  exact ⟨proj ▸ projection k I bounded, dimAtMost_subset ((cubicPlaneIncidence_largeFibre hom G e).trans sub) yd⟩

end DimensionGrowth
