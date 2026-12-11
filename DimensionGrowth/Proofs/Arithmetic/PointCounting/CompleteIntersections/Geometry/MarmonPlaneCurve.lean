/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonJacobianCharts
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonLowDegreeCount
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.FiniteFieldPlaneCurveCount
import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldProjectivePlaneCubic
import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.ProjectedIntegralEquation
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import StacksFrontier.RingTheory.Polynomial.StepanovBound
import TauCeti.RingTheory.MvPolynomial.CommonZero

/-! The smooth plane-curve case of the Hooley–Katz input to Marmon.
The affine bounds of Stepanov and the degree bound on the line at
infinity give one constant over all finite fields. -/

@[expose] public noncomputable section
open MvPolynomial Projectivization
namespace DimensionGrowth.Marmon

/-- The affine chart of a geometrically integral plane curve of degree
at least two misses at most as many rational points as its degree. -/
theorem planeChart_sandwich {k : Type} [Field k] [Fintype k] {d : ℕ} (hd : 2 ≤ d)
    {F : Poly k 3} (form : geoForm d F) :
    let f := firstChart (1 : k) F
    let Z := {x : Vec k 2 | eval x f = 0}
    f.totalDegree = d ∧ Irreducible (geometric f) ∧
      Z.ncard ≤ (hypersurface F).ncard ∧ (hypersurface F).ncard ≤ Z.ncard + d := by
  let ι := algebraMap k (Alg k)
  let f := firstChart (1 : k) F
  have aff : geometric f = firstChart 1 (geometric F) := by
    change map ι (firstChart 1 F) = _
    rw [firstChart_map, map_one]
    rfl
  have hom := form.1.map ι
  have full := firstChart_degree_of_irreducible hom form.2 hd
  have fd : f.totalDegree = d := by
    have h : (geometric f).totalDegree = d := aff ▸ full
    simpa only [geometric, totalDegree, support_map_of_injective _ (algebraMap k (Alg k)).injective] using h
  have irr : Irreducible (geometric f) := aff ▸ firstChart_irreducible hom form.2 (by omega) full
  have recover : homogenized f d = F := by
    apply map_injective ι ι.injective
    rw [homogenized_map]
    change homogenized (geometric f) d = geometric F
    rw [aff]
    exact (homogenized_firstChart hom).2
  have inside := finiteFieldPlaneCurve_card_le_closure f d fd.le
  rw [recover] at inside
  refine ⟨fd, irr, inside, ?_⟩
  simpa only [rename_id, Equiv.coe_refl, AlgHom.id_apply] using
    finiteFieldPlaneCurve_chartCard hd F form.1 form.irreducible (Equiv.refl _)

/-- Uniform Weil error on a geometrically integral plane curve of fixed
degree. Both bounds count points over the given finite field. -/
theorem integralProjectivePlane_count (d : ℕ) (hd : 2 ≤ d) :
    ∃ C ≥ (0 : ℝ), ∀ (k : Type) [Field k] [Fintype k] (F : Poly k 3), geoForm d F →
      |((hypersurface F).ncard : ℝ) - (residueSize k + 1)| ≤ C * √(residueSize k) := by
  obtain ⟨a, lower⟩ := exists_card_zeroSet_ge_of_absolutelyIrreducible.{0} d
  obtain ⟨c, t, hc, ht, upper⟩ := finiteFieldHypersurfaceCount 1 d le_rfl hd
  let C : ℝ := |a| + c + d + 1 + t^2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro k _ _ F form
  let f := firstChart (1 : k) F
  let Z := {x : Vec k 2 | eval x f = 0}
  let q := residueSize k
  have q₁ : 1 ≤ q := by
    change (1 : ℝ) ≤ (Fintype.card k : ℝ)
    exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := k))
  have rt : 1 ≤ √q := (Real.one_le_sqrt).mpr q₁
  have sq : 0 ≤ √q := Real.sqrt_nonneg _
  obtain ⟨fd, irr, lo, hi⟩ := planeChart_sandwich hd form
  have l : q - a * √q ≤ (Z.ncard : ℝ) := lower k f fd.le irr
  have lP : (Z.ncard : ℝ) ≤ (hypersurface F).ncard := by exact_mod_cast lo
  have hP : ((hypersurface F).ncard : ℝ) ≤ Z.ncard + (d : ℝ) := by exact_mod_cast hi
  apply abs_le.mpr
  constructor
  · have ac : a + 1 ≤ C := by
      dsimp only [C]
      linarith [le_abs_self a, Nat.cast_nonneg (α := ℝ) d, sq_nonneg t]
    linarith [mul_le_mul_of_nonneg_right ac sq, add_mul a 1 (√q)]
  · by_cases large : t ≤ q
    · have h := (upper k large f fd irr).2
      change (Z.ncard : ℝ) ≤ q^(1:ℕ) + c*q^(((1:ℕ):ℝ)-1/2) at h
      rw [pow_one, Nat.cast_one, show (1:ℝ)-1/2 = 1/2 by norm_num, ← Real.sqrt_eq_rpow] at h
      have cd : c + d ≤ C := by dsimp only [C]; linarith [abs_nonneg a, sq_nonneg t]
      have dd := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) d) rt
      linarith [mul_le_mul_of_nonneg_right cd sq, add_mul c (d:ℝ) (√q)]
    · have crude : (Z.ncard : ℝ) ≤ q^2 := by
        have h := Z.ncard_le_card
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at h
        change (Z.ncard : ℝ) ≤ (Fintype.card k : ℝ)^(2:ℕ)
        exact_mod_cast h
      have hqt := pow_le_pow_left₀ (zero_le_one.trans q₁) (le_of_not_ge large) 2
      have cap : t^2 + d ≤ C := by dsimp only [C]; linarith [abs_nonneg a]
      linarith [le_mul_of_one_le_right hC rt]

/-- Geometric irreducibility of a smooth hypersurface with at least
three homogeneous coordinates, in any characteristic. -/
theorem smoothHypersurface_geometricIrreducible {k : Type} [Field k] {n d : ℕ} (hn : 2 ≤ n)
    (F : Poly k (n+1)) (hom : F.IsHomogeneous d) (hd : 0 < d)
    (smooth : dimAtMost (singularCI (fun _ : Fin 1 ↦ geometric F)) 0) :
    Irreducible (geometric F) := by
  apply TauCeti.irreducible_of_isHomogeneous (K := Alg k) hn (hom.map _) hd.ne'
  intro x nz on
  have homog (_i : Fin 1) : (geometric F).IsHomogeneous (d-1+1) := by
    rw [Nat.sub_add_cancel hd]
    exact hom.map _
  have rows := independentRows_off_vertex (ds := fun _ : Fin 1 ↦ d-1) homog smooth
    (x := x) (fun _ ↦ on) nz
  by_contra! zero
  exact rows.ne_zero 0 (funext fun i ↦ zero i)

/-- The smooth projective estimate for plane curves, with a single constant
for all finite fields and all positive degrees at most `b`. -/
theorem smoothProjectivePlane_count (b : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (k : Type) [Field k] [Fintype k]
      (fs : Fin 1 → Poly k 3) (ds : Fin 1 → ℕ),
      (∀ i, 1 ≤ ds i ∧ ds i ≤ b ∧ (fs i).IsHomogeneous (ds i)) →
      affineDim (locus (fun i ↦ geometric (fs i))) = ↑(2 : ℕ) →
      dimAtMost (singularCI (fun i ↦ geometric (fs i))) 0 →
      |((projectiveLocus fs).ncard : ℝ) - (residueSize k + 1)| ≤ C * √(residueSize k) := by
  classical
  let I := {i : Fin (b+1) // 2 ≤ i.val}
  choose c positive estimate using fun i : I ↦ integralProjectivePlane_count i.val.val i.property
  let C := ∑ i, c i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ positive i
  refine ⟨C, hC, ?_⟩
  intro k _ _ fs ds deg dim smooth
  by_cases line : ds 0 = 1
  · have hom (i : Fin 1) : (fs i).IsHomogeneous 1 := by
      simpa only [Fin.eq_zero i, line] using (deg i).2.2
    have count := projectiveLinear_count fs hom 2 dim
    have main : ((projectiveLocus fs).ncard : ℝ) = residueSize k + 1 := by
      norm_num [Finset.sum_range_succ] at count
      rw [Nat.add_comm 1 (Fintype.card k)] at count
      dsimp only [residueSize]
      exact_mod_cast count
    rw [main, sub_self, abs_zero]
    exact mul_nonneg hC (Real.sqrt_nonneg _)
  · let i : I := ⟨⟨ds 0, Nat.lt_succ_of_le (deg 0).2.1⟩, by have := (deg 0).1; dsimp; omega⟩
    have same : (fun _ : Fin 1 ↦ geometric (fs 0)) = fun j ↦ geometric (fs j) :=
      funext fun j ↦ congrArg (fun t ↦ geometric (fs t)) (Fin.eq_zero j).symm
    have geom := smoothHypersurface_geometricIrreducible (n := 2) le_rfl (fs 0)
      (deg 0).2.2 (deg 0).1 (same ▸ smooth)
    have bound := estimate i k (fs 0) ⟨(deg 0).2.2, geom⟩
    have locus_eq : projectiveLocus fs = hypersurface (fs 0) :=
      Set.ext fun _ ↦ ⟨fun h ↦ h 0, fun h j ↦ Fin.eq_zero j ▸ h⟩
    rw [locus_eq]
    exact bound.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ ↦ positive j) (Finset.mem_univ i)) (Real.sqrt_nonneg _))

end DimensionGrowth.Marmon
