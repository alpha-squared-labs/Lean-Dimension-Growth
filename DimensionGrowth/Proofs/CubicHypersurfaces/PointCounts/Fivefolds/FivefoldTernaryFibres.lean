/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldFibrePolars
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TernaryPolarPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.LinearCubicQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.QuotientBoxIntersection
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! In the four-heavy branch the partials descend to the three light
coordinates. A single proper intersection accounts for fibres whose
actual difference space has only singular ternary polars. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

def lightTriple (σ : Equiv.Perm (Fin 7)) (y : Vec k 7) : Vec k 3 :=
  fun i ↦ y (σ (i.castAdd 4))

def lightTripleSection (k : Type) [Field k] (σ : Equiv.Perm (Fin 7)) : Vec k 3 →ₗ[k] Vec k 7 :=
  LinearMap.pi (Fin.append (fun i : Fin 3 ↦ LinearMap.proj i) (fun _ : Fin 4 ↦ 0) ∘ σ.symm)

def fourHeavyQuadrics (G : Poly k 7) (σ : Equiv.Perm (Fin 7)) : Vec k 4 →ₗ[k] Poly k 3 :=
  (linearPullback (lightTripleSection k σ)).toLinearMap.comp (fibrePolarMap G (fun i : Fin 4 ↦ σ (Fin.natAdd 3 i)))

theorem fourHeavyQuadrics_value {G : Poly k 7} {w : Vec ℝ 7} (hom : G.IsHomogeneous 3) (weights : normalWeights G w)
    (σ : Equiv.Perm (Fin 7)) (heavy : ∀ i : Fin 4, 1/2 < w (σ (Fin.natAdd 3 i))) (v : Vec k 4) (y : Vec k 7) :
    eval (lightTriple σ y) (fourHeavyQuadrics G σ v) =
    eval y (fibrePolarMap G (fun i : Fin 4 ↦ σ (Fin.natAdd 3 i)) v) := by
  let top (i : Fin 4) := σ (Fin.natAdd 3 i)
  let z := lightTripleSection k σ (lightTriple σ y)
  have fixed (p : Fin 4) : eval z (pderiv (top p) G) = eval y (pderiv (top p) G) := by
    apply eval₂Hom_congr' rfl _ rfl
    intro i hi _
    rcases sortedBlocks_cover (m := 3) (h := 4) σ i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · simp [z,lightTripleSection,lightTriple]
    · exact False.elim ((not_lt_of_ge (heavy j).le) (heavyPartial_lightVars hom weights (heavy p) hi))
  change eval _ (linearPullback _ (fibrePolarMap G top v)) = _
  rw [eval_linearPullback]
  change eval z (∑ p, v p • pderiv (top p) G) = eval y (∑ p, v p • pderiv (top p) G)
  simp only [map_sum,smul_eq_C_mul,map_mul,eval_C,fixed]

theorem fourHeavyQuadrics_injective [Infinite k] {G : Poly k 7} {w : Vec ℝ 7} (hom : G.IsHomogeneous 3)
    (rank : effective G = 7) (weights : normalWeights G w) (σ : Equiv.Perm (Fin 7))
    (heavy : ∀ i : Fin 4, 1/2 < w (σ (Fin.natAdd 3 i))) : Function.Injective (fourHeavyQuadrics G σ) := by
  intro a b eq
  apply fibrePolarMap_injective rank (σ.injective.comp (Fin.natAdd_injective 4 3))
  apply MvPolynomial.funext
  intro y
  exact (fourHeavyQuadrics_value hom weights σ heavy a y).symm.trans
    ((congrArg (eval (lightTriple σ y)) eq).trans (fourHeavyQuadrics_value hom weights σ heavy b y))

theorem fourHeavyQuadrics_homogeneous {G : Poly k 7} (hom : G.IsHomogeneous 3)
    (σ : Equiv.Perm (Fin 7)) (a : Vec k 4) : (fourHeavyQuadrics G σ a).IsHomogeneous 2 := by
  apply homogeneous_linearPullback
  apply (homogeneousSubmodule (Fin 7) k 2).sum_mem
  intro i _
  exact (homogeneousSubmodule (Fin 7) k 2).smul_mem _ hom.pderiv

def fourHeavyRegularDifference (G : Poly k 7) (S : Set (Vec k 7)) (y : Vec k 7) (σ : Equiv.Perm (Fin 7)) : Prop :=
  ∃ v ∈ fibreDifferenceSpan S y (fun i : Fin 3 ↦ σ (i.castAdd 4)) (fun i : Fin 4 ↦ σ (Fin.natAdd 3 i)),
    (quadricHessian k 3 (fourHeavyQuadrics G σ v)).det ≠ 0

theorem fourHeavy_regularDifferenceTest [CharZero k] {G : Poly k 7} {w : Vec ℝ 7} (hom : G.IsHomogeneous 3)
    (rank : effective G = 7) (weights : normalWeights G w) (σ : Equiv.Perm (Fin 7))
    (heavy : ∀ i : Fin 4, 1/2 < w (σ (Fin.natAdd 3 i))) :
    ∃ E : Poly k 7, E.totalDegree ≤ 6 ∧ ¬geometric G ∣ geometric E ∧
      ∀ (S : Set (Vec k 7)) (y : Vec k 7), sortedFibreIsKernel (m := 3) (h := 4) G S y σ →
        eval y E ≠ 0 → fourHeavyRegularDifference G S y σ := by
  let base (i : Fin 3) := σ (i.castAdd 4)
  let Q := fourHeavyQuadrics G σ
  obtain ⟨T,nt,deg,member⟩ := ternarySystem_regularPencil Q (fourHeavyQuadrics_injective hom rank weights σ heavy)
    (fourHeavyQuadrics_homogeneous hom σ)
  let E := rename base T
  have ib : Function.Injective base := σ.injective.comp (Fin.castAdd_injective 3 4)
  let ι := algebraMap k (Alg k)
  have nt' : geometric T ≠ 0 := fun z ↦ nt (MvPolynomial.map_injective ι ι.injective (z.trans (map_zero _).symm))
  have eq : geometric E = rename base (geometric T) := MvPolynomial.map_rename ι base T
  have nz : geometric E ≠ 0 := fun z ↦ nt' ((rename_eq_zero_iff_of_injective _ ib).mp (eq.symm.trans z))
  have outside : (geometric E).degreeOf (σ 6) = 0 := by
    by_contra no
    rw [eq] at no
    obtain ⟨i,_,hi⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr no)
    have idx := congrArg Fin.val (σ.injective hi)
    change i.val = 6 at idx
    have := i.isLt
    omega
  have pos : 0 < (geometric G).degreeOf (σ 6) := by
    change 0 < (MvPolynomial.map ι G).degreeOf _
    simpa only [degreeOf, degrees_map_of_injective G ι.injective] using effective_degreeOf_pos rank (σ 6)
  refine ⟨E,(totalDegree_rename_le ..).trans deg,?_,?_⟩
  · rintro ⟨R,fac⟩
    have non := fac ▸ nz
    rw [fac,degreeOf_mul_eq (left_ne_zero_of_mul non) (right_ne_zero_of_mul non)] at outside
    omega
  intro S y full good
  have gt : eval (lightTriple σ y) T ≠ 0 := by
    change eval (y ∘ base) T ≠ 0
    simpa only [E,eval_rename] using good
  obtain ⟨v,on,reg⟩ := member _ gt
  refine ⟨v,?_,reg⟩
  rw [show fibreDifferenceSpan S y (fun i : Fin 3 ↦ σ (i.castAdd 4)) (fun i : Fin 4 ↦ σ (Fin.natAdd 3 i)) =
    LinearMap.ker ((aeval (R := k) y).toLinearMap.comp (fibrePolarMap G (fun i : Fin 4 ↦ σ (Fin.natAdd 3 i)))) from full]
  exact (fourHeavyQuadrics_value hom weights σ heavy v y).symm.trans on

/-- One proper auxiliary equation treats the zero evaluation and, for
four heavy variables, all remaining singular-only difference systems. -/
theorem fivefoldHeavy_fibreTest [CharZero k] {G : Poly k 7} {w : Vec ℝ 7} (geo : geoForm 3 G)
    (rank : effective G = 7) (weights : normalWeights G w) :
    let σ := Tuple.sort w
    ∃ E : Poly k 7, E.totalDegree ≤ 8 ∧ ¬geometric G ∣ geometric E ∧
      ∀ y : Vec k 7, eval y E ≠ 0 → eval y (pderiv (σ 6) G) ≠ 0 ∧
        (1/2 < w (σ 3) → ∀ S, sortedFibreIsKernel (m := 3) (h := 4) G S y σ → fourHeavyRegularDifference G S y σ) := by
  intro σ
  let P := pderiv (σ 6) G
  let ι := algebraMap k (Alg k)
  have li : LinearIndependent k (fun i ↦ pderiv i G) := linearIndependent_iff_card_eq_finrank_span.mpr
    (by simpa only [Fintype.card_fin,Set.finrank,effective] using rank.symm)
  have ne : geometric P ≠ 0 := fun z ↦ li.ne_zero (σ 6) (MvPolynomial.map_injective ι ι.injective (z.trans (map_zero _).symm))
  have hom : P.IsHomogeneous 2 := geo.1.pderiv
  have proper : ¬geometric G ∣ geometric P := by
    intro div
    have le := totalDegree_le_of_dvd_of_isDomain div ne
    have gd : (geometric G).totalDegree = 3 := (geo.1.map ι).totalDegree geo.2.ne_zero
    have ed : (geometric P).totalDegree = 2 := (hom.map ι).totalDegree ne
    omega
  by_cases four : 1/2 < w (σ 3)
  · have sorted : Monotone (w ∘ σ) := Tuple.monotone_sort w
    obtain ⟨E,deg,nd,regular⟩ := fourHeavy_regularDifferenceTest geo.1 rank weights σ (fun i ↦
      four.trans_le (sorted (show (3:Fin 7) ≤ Fin.natAdd 3 i by change 3 ≤ 3+i.val; omega)))
    refine ⟨P*E,(totalDegree_mul ..).trans (Nat.add_le_add hom.totalDegree_le deg),?_,?_⟩
    · change ¬geometric G ∣ MvPolynomial.map ι (P*E)
      rw [map_mul]
      exact fun dv ↦ (geo.2.prime.dvd_or_dvd dv).elim proper nd
    · intro y good
      rw [map_mul] at good
      exact ⟨left_ne_zero_of_mul good,fun _ S full ↦ regular S y full (right_ne_zero_of_mul good)⟩
  · exact ⟨P,hom.totalDegree_le.trans (by decide),proper,fun _ nz ↦ ⟨nz,fun hf ↦ (four hf).elim⟩⟩

end DimensionGrowth
