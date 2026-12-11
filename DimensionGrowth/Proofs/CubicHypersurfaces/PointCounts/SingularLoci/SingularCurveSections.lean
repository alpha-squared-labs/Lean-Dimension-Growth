/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! Sections containing a projective curve in the original singular locus in the cubic fourfold
count, the short-section counts for cubic fivefolds and sixfolds and the sevenfold count with
large Gauss image. On Gr(4,4+s), pairs of independent singular vectors cost at most 2(s+1)
dimensions, and the sections containing the pair cost 2s. The projection to sections has fibres of
dimension at least four. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped BigOperators
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- Polynomial equations for v lying in the chart section [I | W],
with v and W selected from a common coordinate tuple. -/
def pointIncidenceChart {l r s n : ℕ} (e : Fin r ⊕ Fin s ≃ Fin n)
    (w : Fin (r*s) → Fin l) (v : Fin n → Fin l) : Chart k l :=
  ⟨List.ofFn (fun j : Fin s ↦ (∑ i : Fin r, X (v (e (.inl i))) * X (w (finProdFinEquiv (i,j)))) -
    X (v (e (.inr j)))), []⟩

theorem pointIncidenceChart_mem {l r s n : ℕ} (e : Fin r ⊕ Fin s ≃ Fin n)
    (w : Fin (r*s) → Fin l) (v : Fin n → Fin l) (z : Vec k l) :
    z ∈ (pointIncidenceChart e w v).carrier ↔ z ∘ v ∈ chartSection e (z ∘ w) := by
  simp [pointIncidenceChart, Chart.carrier, chartSection, sub_eq_zero, Function.comp_def]

theorem pointIncidenceChart_bounded {l r s n : ℕ} (e : Fin r ⊕ Fin s ≃ Fin n)
    (w : Fin (r*s) → Fin l) (v : Fin n → Fin l) :
    (pointIncidenceChart (k := k) e w v).bounded (s+2) := by
  refine ⟨by simp [pointIncidenceChart], ?_⟩
  intro f hf
  simp only [pointIncidenceChart, List.append_nil, List.mem_ofFn] at hf
  obtain ⟨j, rfl⟩ := hf
  apply (totalDegree_sub ..).trans (max_le _ (by simp))
  exact totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul ..).trans (by simp)

variable {s n : ℕ}

private def minorChart (a : Fin 2 → Fin n) : Chart k (n+n) :=
  ⟨[], [X ((a 0).castAdd n) * X ((a 1).natAdd n) - X ((a 1).castAdd n) * X ((a 0).natAdd n)]⟩

private theorem minorChart_bounded (a : Fin 2 → Fin n) : (minorChart (k := k) a).bounded 2 := by
  refine ⟨by simp [minorChart], ?_⟩
  intro f hf
  obtain rfl := List.mem_singleton.mp hf
  exact (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans (by simp))
    ((totalDegree_mul ..).trans (by simp)))

private def pairIncidence (U : Chart k n) (e : Fin 4 ⊕ Fin s ≃ Fin n) (a : Fin 2 → Fin n) :
    Chart k ((4*s)+(n+n)) :=
  let p := Fin.natAdd (4*s) (m := (n+n))
  let w := Fin.castAdd (n+n) (n := (4*s))
  (((U.product U).meet (minorChart a)).pullCoordinates p).meet
    ((pointIncidenceChart e w (p ∘ Fin.castAdd n)).meet (pointIncidenceChart e w (p ∘ Fin.natAdd n)))

private theorem pairIncidence_mem (U : Chart k n) (e : Fin 4 ⊕ Fin s ≃ Fin n)
    (a : Fin 2 → Fin n) (W : Vec k (4*s)) (v : Vec k (n+n)) :
    Fin.append W v ∈ (pairIncidence U e a).carrier ↔ v ∈ independentPairSet U.carrier a ∧
      v ∘ Fin.castAdd n ∈ chartSection e W ∧ v ∘ Fin.natAdd n ∈ chartSection e W := by
  simp only [pairIncidence, Chart.meet_mem, Chart.pullCoordinates_mem, Chart.product_mem,
    pointIncidenceChart_mem, Function.comp_def, Fin.append_left, Fin.append_right]
  simp only [independentPairSet, Set.mem_ofPred_eq, minorChart, Chart.carrier,
    List.not_mem_nil, false_implies, implies_true, List.forall_mem_cons, true_and, and_true,
    map_sub, map_mul, eval_X, Function.comp_def]
  tauto

private theorem pairIncidence_bounded {b : ℕ} (U : Chart k n) (hb : U.bounded b)
    (e : Fin 4 ⊕ Fin s ≃ Fin n) (a : Fin 2 → Fin n) :
    (pairIncidence U e a).bounded ((b+b+2)+((s+2)+(s+2))) := by
  apply Chart.bounded_meet _ (Chart.bounded_meet (pointIncidenceChart_bounded ..) (pointIncidenceChart_bounded ..))
  apply Chart.bounded_pullCoordinates
  exact Chart.bounded_meet (Chart.bounded_meet (Chart.bounded_pullCoordinates hb _)
    (Chart.bounded_pullCoordinates hb _)) (minorChart_bounded a)

private theorem pairRows_independent (x y : Vec k n) (a : Fin 2 → Fin n)
    (hn : x (a 0) * y (a 1) - x (a 1) * y (a 0) ≠ 0) :
    LinearIndependent k (Matrix.of ![x,y]).row := by
  apply linearIndependent_fin2.mpr
  constructor
  · intro h
    change y = 0 at h
    simp [h] at hn
  · intro t ht
    change t • y = x at ht
    apply hn
    rw [← ht]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

private theorem pairIncidence_dim [IsAlgClosed k] {b : ℕ} (U : Chart k n) (hb : U.bounded b)
    (hd : dimAtMost U.carrier ((s+1:ℕ):ℤ)) (e : Fin 4 ⊕ Fin s ≃ Fin n) (a : Fin 2 → Fin n) :
    dimAtMost (pairIncidence U e a).carrier (((s+1+(s+1))+(4*s-2*s):ℕ):ℤ) := by
  apply incidence_dimension_over_tail (m := (4*s)) (n := (n+n)) (d := s+1+(s+1)) (e := 4*s-2*s) _
    ⟨_, Chart.complexity_carrier (pairIncidence_bounded U hb e a)⟩ _ (U.product_dimension U (d := s+1) (e := s+1) hd hd)
  · intro z hz
    let w := z ∘ Fin.castAdd (n+n)
    let v := z ∘ Fin.natAdd (4*s)
    have recon : Fin.append w v = z := Fin.append_castAdd_natAdd
    have h := ((pairIncidence_mem U e a w v).mp (recon.symm ▸ hz)).1
    exact (Chart.meet_mem ..).mpr ⟨(Chart.pullCoordinates_mem ..).mpr h.1,
      (Chart.pullCoordinates_mem ..).mpr h.2.1⟩
  · intro v
    by_cases h : v ∈ independentPairSet U.carrier a
    · let x : Vec k n := v ∘ Fin.castAdd n
      let y : Vec k n := v ∘ Fin.natAdd n
      let E := Matrix.of ![x,y]
      apply dimAtMost_subset _ (containingChart_geometry e E (pairRows_independent x y a h.2.2)).2
      intro W hW
      have hrows := ((pairIncidence_mem U e a W v).mp hW).2
      apply (containingChart_iff_rows ..).mpr
      intro i
      fin_cases i
      · exact hrows.1
      · exact hrows.2
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun W hW ↦ h ((pairIncidence_mem U e a W v).mp hW).1)

/-- On Gr(4,4+s) a curve of ambient singular points imposes at
least two conditions when the ambient singular cone has dimension ≤ s+1. -/
theorem singularCurveSection_chartCover (b s n : ℕ) (hs : 1 ≤ s) : ∃ C, ∀ (k : Type) [Field k] [IsAlgClosed k]
    (U : Chart k n) (e : Fin 4 ⊕ Fin s ≃ Fin n), U.bounded b → dimAtMost U.carrier ((s+1:ℕ):ℤ) →
    ∃ Y : Set (Vec k (4*s)), complexity Y C ∧ dimAtMost Y ((4*s-2:ℕ):ℤ) ∧
      ∀ W, ¬ dimAtMost (U.carrier ∩ chartSection e W) 1 → W ∈ Y := by
  classical
  obtain ⟨D, cover⟩ := largeFibreCover (4*s) (n+n)
    (4*s+(n+n)+((b+b+2)+((s+2)+(s+2)))+1) (4*s-2) 3
  let A := Fin 2 → Fin n
  let ord := Fintype.equivFin A
  refine ⟨4*s + Fintype.card A * D, ?_⟩
  intro k _ _ U e hb hd
  choose Y comp dim sub using fun i : Fin (Fintype.card A) ↦ cover k (pairIncidence U e (ord.symm i)).carrier
    (Chart.complexity_carrier (pairIncidence_bounded U hb e _)) (by
      rw [show 4*s-2+(3+1) = (s+1+(s+1))+(4*s-2*s) by omega]; exact pairIncidence_dim U hb hd e _)
  refine ⟨⋃ i, Y i, complexity_iUnion_fin Y comp, dimAtMost_iUnion_fin Y dim, ?_⟩
  intro W hW
  let S := U.carrier ∩ chartSection e W
  obtain ⟨a, ha⟩ := independentPairs_large_dimension S hW
  apply Set.mem_iUnion.mpr
  refine ⟨ord a, sub _ ?_⟩
  rw [Equiv.symm_apply_apply]
  intro h
  apply ha (dimAtMost_subset (T := {v | Fin.append W v ∈ (pairIncidence U e a).carrier}) ?_ h)
  intro v hv
  exact (pairIncidence_mem ..).mpr ⟨⟨hv.1.1, hv.2.1.1, hv.2.2⟩, hv.1.2, hv.2.1.2⟩

/-- On Gr(4,6), sections whose intersection with a fixed chart of
affine dimension at most three contains a set of dimension at least two
lie in bounded complexity and dimension at most six. -/
theorem curveSectionChartCover (b : ℕ) : ∃ C, ∀ (k : Type) [Field k] [IsAlgClosed k]
    (U : Chart k 6) (e : Fin 4 ⊕ Fin 2 ≃ Fin 6), U.bounded b → dimAtMost U.carrier 3 →
    ∃ Y : Set (Vec k 8), complexity Y C ∧ dimAtMost Y 6 ∧
      ∀ W, ¬ dimAtMost (U.carrier ∩ chartSection e W) 1 → W ∈ Y :=
  singularCurveSection_chartCover b 2 6 (by decide)

def singularChart (F : Poly k n) : Chart k n := ⟨F :: List.ofFn (fun i ↦ pderiv i F), []⟩

theorem singularChart_carrier (F : Poly k n) : (singularChart F).carrier = singularCone F := by
  ext x
  simp only [singularChart, Chart.carrier, singularCone, Set.mem_ofPred_eq, List.forall_mem_cons,
    List.forall_mem_ofFn_iff, List.not_mem_nil, false_implies, implies_true, and_true]

theorem singularChart_bounded_general {F : Poly k n} (hF : F.totalDegree ≤ 3) : (singularChart F).bounded (max (n+1) 3) := by
  refine ⟨by simp [singularChart], ?_⟩
  intro g hg
  simp only [singularChart, List.append_nil, List.mem_cons, List.mem_ofFn] at hg
  rcases hg with rfl | ⟨i, rfl⟩
  · exact hF.trans (le_max_right ..)
  · exact (totalDegree_pderiv_le ..).trans (by omega)

theorem singularChart_bounded {F : Poly k 6} (hF : F.totalDegree ≤ 3) : (singularChart F).bounded 7 := singularChart_bounded_general hF

/-- The singular-curve branch of the cubic fourfold count, in the original widths
over any fixed number field. The cubic and its singular cone are tested
geometrically. The dimension hypothesis is the singular-locus bound for
a normal fourfold. The constant is chosen before the equation. -/
theorem grassmannSingularCurve_count (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1 : ℝ), ∀ (F : Poly (Alg K) 6) (L : Fin 4 → ℝ),
      F.totalDegree ≤ 3 → dimAtMost (singularCone F) 3 → 1 ≤ L 0 → (∀ i, L 0 ≤ L i) →
      CardBound {U : Submodule K (Vec K 6) | (¬ dimAtMost (singularCone F ∩ (baseSpace U : Set _)) 1) ∧
        ∃ z : Fin 4 → Vec K 6, LinearIndependent K z ∧ Submodule.span K (Set.range z) = U ∧
          ∀ i, z i ∈ integralBox K 6 (L i)} (C * (∏ i, L i) ^ 5 * L 0 ^ 2) := by
  classical
  obtain ⟨b, cover⟩ := curveSectionChartCover 7
  obtain ⟨C, hc, count⟩ := grassmannChart_count K b 3 2 5 rfl
  refine ⟨C, hc, ?_⟩
  intro F L degree singular hL small
  let T := {U : Submodule K (Vec K 6) | (¬ dimAtMost (singularCone F ∩ (baseSpace U : Set _)) 1) ∧
    ∃ z : Fin 4 → Vec K 6, LinearIndependent K z ∧ Submodule.span K (Set.range z) = U ∧
      ∀ i, z i ∈ integralBox K 6 (L i)}
  have hd : dimAtMost (singularChart F).carrier 3 := singularChart_carrier F ▸ singular
  choose Y comp dim inc using fun e ↦ cover (Alg K) (singularChart F) e (singularChart_bounded degree) hd
  have estimate := count T Y 2 L (by decide) hL small (fun e ↦ ⟨comp e, dim e⟩) (fun _ h ↦ h.2) (by
    intro z _ hz e hp
    apply inc
    rw [singularChart_carrier]
    exact fun h ↦ hz.1 (dimAtMost_subset (Set.inter_subset_inter_right _ (baseSpace_subset_chartSection e z hp)) h))
  have pos : L 0 ≠ 0 := by linarith
  convert estimate using 1
  field_simp

end DimensionGrowth
