/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.SingularCurveSections
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFlags
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! Tangency along a curve in the smooth locus. In Gr(4,s+4), the
affine smooth point has dimension at most s+3 and the section flags
above it have dimension at most 3(s−1). A projective curve contributes
at least two dimensions of affine tangent vectors. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped BigOperators
namespace DimensionGrowth

variable {k : Type} [Field k]

def gradientAt {n : ℕ} (F : Poly k n) (x : Vec k n) : Vec k n := fun i ↦ eval x (pderiv i F)

/-- Smooth nonzero vectors of the hypersurface where the section is in
the tangent hyperplane. All point and hyperplane conditions are geometric. -/
def smoothTangencies {n : ℕ} (F : Poly k n) (U : Submodule k (Vec k n)) : Set (Vec k n) :=
  {x | x ≠ 0 ∧ eval x F = 0 ∧ gradientAt F x ≠ 0 ∧ x ∈ U ∧ ∀ v ∈ U, dot v (gradientAt F x) = 0}

variable {s n : ℕ}

/-- Smooth tangent vectors expressed in the original Grassmann chart. -/
def chartTangencies (F : Poly k n) (e : Fin 4 ⊕ Fin s ≃ Fin n) (W : Vec k (4*s)) :
    Set (Vec k n) := {x | x ≠ 0 ∧ eval x F = 0 ∧ gradientAt F x ≠ 0 ∧
      x ∈ chartSection e W ∧ chartInHyperplane e W (gradientAt F x)}

def tangentEquations {r : ℕ} (F : Poly k n) (e : Fin r ⊕ Fin s ≃ Fin n) :
    Fin r → Poly k ((r*s)+n) :=
  let p := Fin.natAdd (r*s) (m := n)
  fun i ↦ (∑ j : Fin s, X ((finProdFinEquiv (i,j)).castAdd n) * rename p (pderiv (e (.inr j)) F)) +
    rename p (pderiv (e (.inl i)) F)

def tangentChart {r : ℕ} (F : Poly k n) (e : Fin r ⊕ Fin s ≃ Fin n) (i j : Fin n) : Chart k ((r*s)+n) :=
  let p := Fin.natAdd (r*s) (m := n)
  (pointIncidenceChart e (Fin.castAdd n) p).meet
    ⟨rename p F :: List.ofFn (tangentEquations F e), [X (p i), rename p (pderiv j F)]⟩

theorem tangentChart_mem {r : ℕ} (F : Poly k n) (e : Fin r ⊕ Fin s ≃ Fin n) (i j : Fin n)
    (W : Vec k (r*s)) (x : Vec k n) : Fin.append W x ∈ (tangentChart F e i j).carrier ↔
      x ∈ chartSection e W ∧ eval x F = 0 ∧ chartInHyperplane e W (gradientAt F x) ∧
        x i ≠ 0 ∧ gradientAt F x j ≠ 0 := by
  rw [tangentChart, Chart.meet_mem, pointIncidenceChart_mem]
  simp only [Chart.carrier, chartInHyperplane, gradientAt, Set.mem_ofPred_eq, List.forall_mem_cons,
    List.forall_mem_ofFn_iff, List.not_mem_nil, false_implies, implies_true, and_true,
    tangentEquations, eval_rename, map_add, map_sum, map_mul, eval_X, Function.comp_def,
    Fin.append_left, Fin.append_right, add_eq_zero_iff_eq_neg]
  tauto

theorem tangentChart_bounded {F : Poly k n} (hd : F.totalDegree ≤ 3)
    (e : Fin 4 ⊕ Fin s ≃ Fin n) (i j : Fin n) : (tangentChart F e i j).bounded (s+2+7) := by
  have der (a : Fin n) : (rename (Fin.natAdd (4*s)) (pderiv a F)).totalDegree ≤ 2 :=
    (totalDegree_rename_le ..).trans ((totalDegree_pderiv_le ..).trans (by omega))
  have eqs (l : Fin 4) : (tangentEquations F e l).totalDegree ≤ 3 := by
    apply (totalDegree_add ..).trans (max_le _ ((der _).trans (by decide)))
    apply totalDegree_finsetSum_le
    intro v _
    exact (totalDegree_mul ..).trans (by rw [totalDegree_X]; have := der (e (.inr v)); omega)
  apply Chart.bounded_meet (b := s+2) (c := 7) (pointIncidenceChart_bounded ..)
  refine ⟨by simp, ?_⟩
  intro f hf
  simp only [List.mem_append, List.mem_cons, List.mem_ofFn, List.not_mem_nil, or_false] at hf
  rcases hf with (rfl | ⟨l, rfl⟩) | (rfl | rfl)
  · exact (totalDegree_rename_le ..).trans (hd.trans (by decide))
  · exact (eqs l).trans (by decide)
  · simp
  · exact (der j).trans (by decide)

private theorem tangentIncidence_complexity {F : Poly k n} (hd : F.totalDegree ≤ 3)
    (e : Fin 4 ⊕ Fin s ≃ Fin n) : complexity (joint (chartTangencies F e)) ((4*s+n)+(n*n)*((4*s+n)+(s+2+7)+1)) := by
  let p (i : Fin (n*n)) := finProdFinEquiv.symm i
  let V (i : Fin (n*n)) := (tangentChart F e (p i).1 (p i).2).carrier
  have decomp : joint (chartTangencies F e) = ⋃ i, V i := by
    ext z
    let W := z ∘ Fin.castAdd n
    let x := z ∘ Fin.natAdd (4*s)
    have eq : Fin.append W x = z := Fin.append_castAdd_natAdd
    constructor
    · rintro ⟨hx, fz, hg, hw, hl⟩
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra! h; exact hx (funext h)
      obtain ⟨j, hj⟩ : ∃ j, gradientAt F x j ≠ 0 := by by_contra! h; exact hg (funext h)
      apply Set.mem_iUnion.mpr
      refine ⟨finProdFinEquiv (i,j), ?_⟩
      simp only [V, p, Equiv.symm_apply_apply, ← eq]
      exact (tangentChart_mem ..).mpr ⟨hw, fz, hl, hi, hj⟩
    · rintro h
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      have hz := (tangentChart_mem F e (p i).1 (p i).2 W x).mp (eq.symm ▸ hi)
      exact ⟨fun h ↦ hz.2.2.2.1 (congrFun h _), hz.2.1, fun h ↦ hz.2.2.2.2 (congrFun h _), hz.1, hz.2.2.1⟩
  rw [decomp]
  exact complexity_iUnion_fin V (fun _ ↦ Chart.complexity_carrier (tangentChart_bounded hd e _ _))

private theorem tangentIncidence_dim [IsAlgClosed k] {F : Poly k (n+1)} (hn : F ≠ 0)
    (hd : F.totalDegree ≤ 3) (e : Fin 4 ⊕ Fin (s+1) ≃ Fin (n+1)) : dimAtMost (joint (chartTangencies F e)) ((n+3*s:ℕ):ℤ) := by
  apply incidence_dimension_over_tail (m := 4*(s+1)) (n := n+1) (d := n) (e := 3*s) _
    ⟨_, tangentIncidence_complexity hd e⟩ _ (hypersurface_dimAtMost (d := n) hn) (fun _ hz ↦ hz.2.1)
  intro x
  let Z := {w : Vec k (4*(s+1)) | Fin.append w x ∈ joint (chartTangencies F e)}
  have slice (w : Vec k (4*(s+1))) : w ∈ Z ↔ x ∈ chartTangencies F e w := by
    simp only [Z, joint, Set.mem_ofPred_eq, Fin.append_left, Fin.append_right]
  rcases Z.eq_empty_or_nonempty with empty | ⟨w, hw⟩
  · exact Or.inl empty
  have hx := (slice w).mp hw
  exact dimAtMost_subset (fun w hw ↦ ((slice w).mp hw).2.2.2)
    (grassmannFlag_dimension e x (gradientAt F x) hx.1 hx.2.2.1)

/-- The family with a curve of smooth tangencies lies in a uniform
codimension-two cover on every original Grassmann chart. -/
theorem smoothTangencySection_chartCover (m s : ℕ) (dim : 4+(s+1)=m+1) :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] (F : Poly k (m+1)) (e : Fin 4 ⊕ Fin (s+1) ≃ Fin (m+1)),
      F ≠ 0 → F.totalDegree ≤ 3 → ∃ Y : Set (Vec k (4*(s+1))), complexity Y b ∧ dimAtMost Y ((4*(s+1)-2:ℕ):ℤ) ∧
        ∀ W, ¬ dimAtMost (chartTangencies F e W) 1 → W ∈ Y := by
  let N := m+1
  let h := 4*(s+1)
  obtain ⟨b, cover⟩ := largeFibreCover h N ((h+N)+(N*N)*((h+N)+(s+1+2+7)+1)) (h-2) 1
  refine ⟨b, ?_⟩
  intro k _ _ F e hn hd
  obtain ⟨Y, hc, dim, sub⟩ := cover k _ (tangentIncidence_complexity hd e) (by
    rw [show h-2+(1+1) = m+3*s by dsimp only [h]; omega]; exact tangentIncidence_dim hn hd e)
  refine ⟨Y, hc, dim, fun W hw ↦ sub ?_⟩
  have eq : {x | Fin.append W x ∈ joint (chartTangencies F e)} = chartTangencies F e W := by
    ext x
    simp only [joint, Set.mem_ofPred_eq, Fin.append_left, Fin.append_right]
  change ¬ dimAtMost {x | Fin.append W x ∈ joint (chartTangencies F e)} 1
  rwa [eq]

/-- The Gr(4,6) instance used in the fourfold theorem. -/
theorem tangentCurveChartCover :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] (F : Poly k 6) (e : Fin 4 ⊕ Fin 2 ≃ Fin 6),
      F ≠ 0 → F.totalDegree ≤ 3 → ∃ Y : Set (Vec k 8), complexity Y b ∧ dimAtMost Y 6 ∧
        ∀ W, ¬ dimAtMost (chartTangencies F e W) 1 → W ∈ Y := smoothTangencySection_chartCover 5 1 rfl

/-- The number-field count for tangency along a curve in the original
smooth locus. Its constant is uniform over all equations and widths. -/
theorem grassmannTangentCurve_count (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1 : ℝ), ∀ (F : Poly (Alg K) 6) (L : Fin 4 → ℝ),
      F ≠ 0 → F.totalDegree ≤ 3 → 1 ≤ L 0 → (∀ i, L 0 ≤ L i) →
      CardBound {U : Submodule K (Vec K 6) | (¬ dimAtMost (smoothTangencies F (baseSpace U)) 1) ∧
        ∃ z : Fin 4 → Vec K 6, LinearIndependent K z ∧ Submodule.span K (Set.range z) = U ∧
          ∀ i, z i ∈ integralBox K 6 (L i)} (C * (∏ i, L i) ^ 5 * L 0 ^ 2) := by
  classical
  obtain ⟨b, cover⟩ := tangentCurveChartCover
  obtain ⟨C, hc, count⟩ := grassmannChart_count K b 3 2 5 rfl
  refine ⟨C, hc, ?_⟩
  intro F L hn hd hL small
  let T := {U : Submodule K (Vec K 6) | (¬ dimAtMost (smoothTangencies F (baseSpace U)) 1) ∧
    ∃ z : Fin 4 → Vec K 6, LinearIndependent K z ∧ Submodule.span K (Set.range z) = U ∧
      ∀ i, z i ∈ integralBox K 6 (L i)}
  choose Y comp dim inc using fun e ↦ cover (Alg K) F e hn hd
  have estimate := count T Y 2 L (by decide) hL small (fun e ↦ ⟨comp e, dim e⟩) (fun _ h ↦ h.2) (by
    intro z _ hz e hp
    apply inc
    intro dimW
    apply hz.1 (dimAtMost_subset ?_ dimW)
    intro x hx
    obtain ⟨hv, he, hg, hs, ht⟩ := hx
    exact ⟨hv, he, hg, baseSpace_subset_chartSection e z hp hs, chartInHyperplane_of_baseSpace e z hp _ ht⟩)
  have pos : L 0 ≠ 0 := by linarith
  convert estimate using 1
  field_simp

end DimensionGrowth
