/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.CoarseCutoffSlices
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilCharts
import Mathlib.Algebra.MvPolynomial.Funext

/-! The plane cubic base in the count for nonnormal cubics and cones with plane cubic base. An
integral coordinate section is chosen from a fixed finite list. Only its completion incurs a
height cost. The quotient map, whose coefficients may be large, is used solely to factor the
homogenizations of the affine slices. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {m s : ℕ}

/-- The homogeneous parametrization of the parallel affine slice
with trailing coordinates fixed to z. The first source coordinate is t. -/
def parallelSliceMap (z : Vec k s) : Vec k (m+1) →ₗ[k] Vec k (m+s) where
  toFun v := Fin.append (Fin.tail v) (v 0 • z)
  map_add' v w := by
    funext i
    cases i using Fin.addCases <;> simp [Fin.tail,add_smul]
  map_smul' a v := by
    funext i
    cases i using Fin.addCases <;> simp [Fin.tail,mul_assoc]

theorem homogenized_parallelSlice [Infinite k] {P : Poly k (m+s)} {d : ℕ}
    (hom : P.IsHomogeneous d) (z : Vec k s) :
    homogenized (freezeTrailing z P) d = linearPullback (parallelSliceMap z) P := by
  have chart : freezeTrailing z P = firstChart 1 (linearPullback (parallelSliceMap z) P) := by
    apply MvPolynomial.funext
    intro x
    simp [eval_freezeTrailing,firstChart_eval,eval_linearPullback,parallelSliceMap]
  rw [chart]
  exact (homogenized_firstChart (homogeneous_linearPullback _ hom)).2

variable (K : Type) [Field K] [NumberField K]

/-- The count for nonnormal cubics and cones with plane cubic base uses the same affine estimate
and the same box enlargement for all equations and slices after a frame has been selected. -/
theorem ruledParallelSlices_count (affine : Claim.affineRuledCubic) (s : ℕ)
    (frames : Finset (Fin 3 → Vec ℤ (3+s))) (family : Family K (3+s))
    (select : ∀ (F : Poly K (3+s)) (B : ℝ), geoForm 3 F → 2 ≤ B → family F B →
      ∃ A ∈ frames, let cols (i j) := (A i j : K)
        Function.Injective (ternaryFrameMap cols) ∧ geoForm 3 (restricted F cols) ∧
        ∀ e : Vec K (3+s) ≃ₗ[K] Vec K (3+s),
          (∀ x : Vec K 3, e (Fin.append x (0 : Vec K s)) = ternaryFrameMap cols x) →
          ∀ z : Vec K s, let H := homogenized (freezeTrailing z (linearPullback e.toLinearMap F)) 3
            effective H < 4 ∨ ∃ U : Submodule (Alg K) (Vec (Alg K) 4),
              finrank (Alg K) U = 2 ∧ (U : Set _) ⊆ singularCone (geometric H)) :
    withEpsilon K (3+s) family := by
  intro ε hε
  obtain ⟨D,hD,estimate⟩ := affine K ε hε
  obtain ⟨M,hM,complete⟩ := finiteTernaryCompletions K s frames
  let S := (3:ℝ)^finrank ℚ K
  let p := (s:ℝ)+1+ε
  have Mp : 0 < M := zero_lt_one.trans_le hM
  refine ⟨S^s*D*M^p,by dsimp only [S]; positivity,?_⟩
  intro F geo B hB familyF
  obtain ⟨A,hA,inj,base,ruled⟩ := select F B geo hB familyF
  let cols (i j) := (A i j : K)
  obtain ⟨e,completion,transfer⟩ := complete A hA inj
  let P := linearPullback e.toLinearMap F
  have hom : P.IsHomogeneous 3 := homogeneous_linearPullback _ geo.1
  let T := M*B
  have Bp : 0 < B := by linarith
  have hT : 2 ≤ T := hB.trans (le_mul_of_one_le_left Bp.le hM)
  have each (z : Vec K s) (_ : z ∈ integralBox K s T) :
      CardBound (zeroBox (freezeTrailing z P) T) (D*T^(1+ε)) := by
    have top : homogeneousComponent 3 (freezeTrailing z P) = restricted F cols :=
      completedTernarySlice_top F geo.1 cols e completion z
    have nz : restricted F cols ≠ 0 := base.irreducible.ne_zero
    have deg : (freezeTrailing z P).totalDegree = 3 :=
      (cubicSlice_leading P hom z).1.antisymm (le_of_not_gt fun h ↦
        nz (top.symm.trans (homogeneousComponent_eq_zero 3 _ h)))
    exact estimate _ deg (top ▸ base) (ruled e completion z) T hT
  have count := parallelSliceBox_count P (by linarith : 1 ≤ T)
    (mul_nonneg hD.le (Real.rpow_nonneg (by linarith : 0 ≤ T) _)) each
  refine ⟨atHeight_finite _ _, (Nat.cast_le.mpr (transfer F B geo.1 (by linarith))).trans
    (count.2.trans_eq ?_)⟩
  change (S*T)^s * (D*T^(1+ε)) = S^s*D*M^p * B^(((3+s : ℕ):ℝ)-2+ε)
  have exp : (((3+s : ℕ):ℝ)-2+ε) = p := by dsimp [p]; push_cast; ring
  rw [exp,mul_pow,← Real.rpow_natCast T s]
  calc
    _ = S^s*D*T^p := by
      rw [show p = (s:ℝ)+(1+ε) by dsimp [p]; ring,
        Real.rpow_add (by linarith : 0 < T) (s:ℝ) (1+ε)]
      ring
    _ = _ := by dsimp only [T]; rw [Real.mul_rpow Mp.le Bp.le]; ring

/-- The plane cubic base alternative of the count for nonnormal cubics and cones with plane cubic
base over every fixed number field. The affine surface in each slice factors through the same
ternary cubic. This includes the slice with zero trailing coordinates. -/
theorem planeCubicBase_of_affineRuled (affine : Claim.affineRuledCubic) (n : ℕ) :
    withEpsilon K n (fun F _ ↦ 2 ≤ n-2 ∧ effective F = 3) := by
  classical
  by_cases hn : 2 ≤ n-2
  swap
  · exact fun _ _ ↦ ⟨1,one_pos,fun _ _ _ _ h ↦ (hn h.1).elim⟩
  obtain ⟨s,rfl⟩ : ∃ s, n = 3+s := ⟨n-3,by omega⟩
  let axes (a : Fin 3 → Fin (3+s)) (i : Fin 3) : Vec ℤ (3+s) := Pi.single (a i) 1
  apply ruledParallelSlices_count K affine s (Finset.univ.image axes)
  intro F B geo _ familyF
  obtain ⟨a,Q,split,factor⟩ := ternaryVertexQuotient F familyF.2
  let J := ternaryCoordinateSection (k := K) a
  let G := linearPullback J F
  have cols : (fun i j ↦ (axes a i j : K)) = (fun i ↦ Pi.single (a i) 1) := by
    funext i j
    simp [axes,Pi.single_apply]
  refine ⟨axes a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,?_⟩
  dsimp only
  rw [cols,restricted_eq_linearPullback]
  refine ⟨Function.LeftInverse.injective (show Function.LeftInverse Q J from split),
    splitQuotient_geoForm Q J split geo (homogeneous_linearPullback J geo.1) factor,?_⟩
  intro e _ z
  left
  rw [homogenized_parallelSlice (homogeneous_linearPullback e.toLinearMap geo.1) z]
  let L := (Q.comp e.toLinearMap).comp (parallelSliceMap (m := 3) z)
  have eq : linearPullback (parallelSliceMap z) (linearPullback e.toLinearMap F) = linearPullback L G := by
    apply MvPolynomial.funext
    intro x
    simp only [eval_linearPullback]
    exact congrArg (eval (e (parallelSliceMap z x))) factor |>.trans (eval_linearPullback ..)
  rw [eq]
  exact (effective_pullback_le L G).trans_lt (by decide)

end DimensionGrowth
