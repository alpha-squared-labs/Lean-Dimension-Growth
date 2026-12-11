/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicSlices
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeSiegel
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
import Mathlib.NumberTheory.Height.MvPolynomial

/-! Two counting steps for the coefficient cutoff. Balance after the
projective change of coordinates, then sum integral zeros over the
actual complementary coordinates in that box. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K] {n m s : ℕ}

/-- A fixed change of coordinates costs a constant in the relative width.
The constant is independent of the equation, its degree and the height. -/
theorem projectiveBoxInCoordinates [Nonempty (Fin n)] (e : Vec K n ≃ₗ[K] Vec K n) :
    ∃ M ≥ (1 : ℝ), ∀ {d : ℕ} (F : Poly K n), F.IsHomogeneous d → ∀ B ≥ (1 : ℝ),
      (atHeight (hypersurface F) B).ncard ≤ (zeroBox (linearPullback e.toLinearMap F) (M*B)).ncard := by
  classical
  let A (j : Fin n × Fin n) := e.symm.toLinearMap.toMatrix' j.1 j.2
  let H := (Nat.card (Fin n) ^ Height.totalWeight K : ℝ) * Height.mulHeight A
  have height (x : Vec K n) : Height.mulHeight (e.symm x) ≤ H * Height.mulHeight x := by
    have h := Height.mulHeight_linearMap_apply_le A x
    change Height.mulHeight (e.symm.toLinearMap.toMatrix'.mulVec x) ≤ H * Height.mulHeight x at h
    rwa [LinearMap.toMatrix'_mulVec] at h
  obtain ⟨c, hc, balanced⟩ := balancedIntegralTuple K
  let M := max 1 (c*H)
  have hM : 1 ≤ M := le_max_left ..
  have nz (p : Point K n) : e.symm p.rep ≠ 0 := e.symm.map_ne_zero_iff.mpr p.rep_ne_zero
  choose a box using fun p : Point K n ↦ balanced n _ (nz p)
  let z (p : Point K n) := (a p : K) • e.symm p.rep
  have back (p) : e (z p) = (a p : K) • p.rep := by simp [z]
  have ne (p) : e (z p) ≠ 0 := (back p) ▸ smul_ne_zero (a p).ne_zero p.rep_ne_zero
  have project (p) : Projectivization.mk K (e (z p)) (ne p) = p :=
    ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨(a p:K), (back p).symm⟩).trans p.mk_rep
  have inj : Function.Injective z := by
    intro p q eq
    rw [← project p, ← project q]
    congr 1
    exact congrArg e eq
  refine ⟨M, hM, ?_⟩
  intro d F hom B hB
  have maps : Set.MapsTo z (atHeight (hypersurface F) B) (zeroBox (linearPullback e.toLinearMap F) (M*B)) := by
    intro p hp
    have repHeight : Height.mulHeight p.rep = p.mulHeight := by
      simpa only [Projectivization.mulHeight_mk] using congrArg Projectivization.mulHeight p.mk_rep
    have size : c * Height.mulHeight (e.symm p.rep) ≤ M*B := calc
      _ ≤ c * (H * Height.mulHeight p.rep) := mul_le_mul_of_nonneg_left (height _) (zero_le_one.trans hc)
      _ = (c*H)*p.mulHeight := by rw [repHeight, ← mul_assoc c H p.mulHeight]
      _ ≤ M*B := mul_le_mul (le_max_right ..) hp.2 p.mulHeight_pos.le (zero_le_one.trans hM)
    refine ⟨⟨(box p).1, fun i v ↦ ((box p).2 i v).trans size⟩, ?_⟩
    rw [eval_linearPullback, show e.toLinearMap (z p) = _ from back p, hom.eval_smul,
      show eval p.rep F = 0 from hp.1, mul_zero]
  exact Set.ncard_le_ncard_of_injOn z maps inj.injOn (zeroBox_finite _ _ (one_le_mul_of_one_le_of_one_le hM hB))

/-- Uniformly bounded fibres over the final s coordinates cost at most
one relative box factor per frozen coordinate. -/
theorem parallelSliceBox_count (F : Poly K (m+s)) {T U : ℝ} (hT : 1 ≤ T) (hU : 0 ≤ U)
    (slices : ∀ z ∈ integralBox K s T, CardBound (zeroBox (freezeTrailing z F) T) U) :
    CardBound (zeroBox F T) (((3 : ℝ) ^ Module.finrank ℚ K * T)^s * U) := by
  classical
  let scalar := integralWidth_card K T hT
  let Z := Fintype.piFinset (fun _ : Fin s ↦ scalar.1.toFinset)
  have inBox (z : Z) : z.val ∈ integralBox K s T := by
    have coords (j) := scalar.1.mem_toFinset.mp (Fintype.mem_piFinset.mp z.property j)
    exact ⟨fun j ↦ (coords j).1, fun j ↦ (coords j).2⟩
  let slice (z : Z) := (fun x : Vec K m ↦ Fin.append x z.val) '' zeroBox (freezeTrailing z.val F) T
  have each (z : Z) : CardBound (slice z) U := by
    obtain ⟨finite, bound⟩ := slices z.val (inBox z)
    exact ⟨finite.image _, (Nat.cast_le.mpr (Set.ncard_image_le finite)).trans bound⟩
  have covers (p) (hp : p ∈ zeroBox F T) : ∃ z, p ∈ slice z := by
    let x (i : Fin m) := p (i.castAdd s)
    let z (i : Fin s) := p (i.natAdd m)
    have mem : z ∈ Z := Fintype.mem_piFinset.mpr fun i ↦ scalar.1.mem_toFinset.mpr ⟨hp.1.1 _,hp.1.2 _⟩
    have eq : Fin.append x z = p := Fin.append_castAdd_natAdd
    refine ⟨⟨z,mem⟩, x, ⟨⟨fun i ↦ hp.1.1 _, fun i ↦ hp.1.2 _⟩, ?_⟩, eq⟩
    simpa only [eval_freezeTrailing, eq] using hp.2
  apply (cardBound_of_finite_cover (zeroBox F T) slice covers each).weaken
  apply mul_le_mul_of_nonneg_right _ hU
  simpa only [Z, Fintype.card_coe, Fintype.card_piFinset, Fin.prod_const, Nat.cast_pow,
    ← Set.ncard_eq_toFinset_card _ scalar.1] using
    pow_le_pow_left₀ (Nat.cast_nonneg _) scalar.2 s

end DimensionGrowth
