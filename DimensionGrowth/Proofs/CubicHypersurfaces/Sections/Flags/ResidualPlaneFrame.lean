/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicProjection
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Lifting a projected conic back to its original plane by a matrix
over the ground field. No rational point on the conic is required. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k]

private def projectedFrameMatrix (y : Vec k 4) (A : Matrix (Fin 3) (Fin 4) k) : Mat k 4 :=
  Matrix.of (Fin.cons y A.row)

private theorem projectedFrame_apply (y : Vec k 4) (A : Matrix (Fin 3) (Fin 4) k) (x : Vec k 4) :
    (projectedFrameMatrix y A).mulVec x = Fin.cons (dot y x) (A.mulVec x) := by
  funext i
  induction i using Fin.cases with
  | zero => rfl
  | succ i => simp [projectedFrameMatrix,Matrix.mulVec]

private theorem projectedFrame_map {E : Type} [Field E] (ι : k →+* E) (y : Vec k 4)
    (A : Matrix (Fin 3) (Fin 4) k) :
    (projectedFrameMatrix y A).map ι = projectedFrameMatrix (ι ∘ y) (A.map ι) := by
  ext i j
  induction i using Fin.cases with
  | zero => rfl
  | succ i => simp [projectedFrameMatrix]

private def planeInclusion (k : Type) [Field k] : Matrix (Fin 4) (Fin 3) k :=
  Matrix.of (Fin.cons 0 (1 : Mat k 3).row)

private theorem inclusion_apply (x : Vec k 3) : (planeInclusion k).mulVec x = Fin.cons 0 x := by
  funext i
  induction i using Fin.cases with
  | zero => simp [planeInclusion,Matrix.mulVec,dotProduct]
  | succ i =>
    rw [Fin.cons_succ]
    change (Fin.cons (α := fun _ : Fin 4 ↦ Vec k 3) 0 (1 : Mat k 3).row i.succ) ⬝ᵥ x = x i
    rw [Fin.cons_succ]
    exact congrFun (Matrix.one_mulVec x) i

private theorem inclusion_map {E : Type} [Field E] (ι : k →+* E) :
    (planeInclusion k).map ι = planeInclusion E := by
  ext i j
  induction i using Fin.cases with
  | zero => simp [planeInclusion]
  | succ i => simp [planeInclusion,Matrix.one_apply]

/-- The inverse of a plane projection onto a geometrically integral
conic is represented by a rational four-by-three matrix, including over
fields where the conic has no rational point. -/
theorem projectedConic_rationalFrame (S : Set (Vec (Alg k) 4)) (y : Vec k 4) (ny : y ≠ 0)
    (A : Matrix (Fin 3) (Fin 4) k) (Q : Poly k 3) (geo : geoForm 2 Q)
    (plane : ∀ z ∈ S, dot (algebraMap k (Alg k) ∘ y) z = 0)
    (image : (A.map (algebraMap k (Alg k))).mulVec '' S = {x | eval x (geometric Q) = 0}) :
    ∃ J : Matrix (Fin 4) (Fin 3) k, Function.Injective J.mulVec ∧
      Function.Injective (J.map (algebraMap k (Alg k))).mulVec ∧
      S = (J.map (algebraMap k (Alg k))).mulVec '' {x | eval x (geometric Q) = 0} := by
  classical
  let E := Alg k
  let ι := algebraMap k E
  let T := projectedFrameMatrix y A
  let N := A.map ι
  let m := dotProductEquiv E (Fin 4) (ι ∘ y)
  have ne : ι ∘ y ≠ 0 := fun eq ↦ ny (funext fun i ↦ ι.injective ((congrFun eq i).trans ι.map_zero.symm))
  have bij := projectedConic_planeBijective S (ι ∘ y) ne N.mulVecLin (geometric Q) (geo.1.map _) geo.2 plane image
  have evalT (z : Vec E 4) : (T.map ι).mulVec z = Fin.cons (m z) (N.mulVec z) := by
    rw [show T = projectedFrameMatrix y A from rfl,projectedFrame_map,projectedFrame_apply]
    rfl
  have injT : Function.Injective (T.map ι).mulVec := by
    change Function.Injective (T.map ι).mulVecLin
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    change (T.map ι).mulVec z = 0 at hz
    rw [evalT] at hz
    have mz : m z = 0 := congrFun hz 0
    have nz : N.mulVec z = 0 := funext fun i ↦ by simpa using congrFun hz i.succ
    have h := bij.1 (a₁ := (⟨z,mz⟩ : LinearMap.ker m)) (a₂ := 0)
      (by change N.mulVec z = N.mulVec 0; rw [nz,Matrix.mulVec_zero])
    exact congrArg Subtype.val h
  have nT := ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp injT)).ne_zero
  have unit : IsUnit T.det := isUnit_iff_ne_zero.mpr (fun z ↦ nT ((ι.map_det T).symm.trans (z ▸ ι.map_zero)))
  let J := T⁻¹ * planeInclusion k
  have TJ : T*J = planeInclusion k := T.mul_nonsing_inv_cancel_left _ unit
  have TJ' : T.map ι * J.map ι = planeInclusion E := by
    rw [← Matrix.map_mul,TJ,inclusion_map]
  have lift (z : Vec E 3) : (T.map ι).mulVec ((J.map ι).mulVec z) = Fin.cons 0 z := by
    rw [Matrix.mulVec_mulVec,TJ',inclusion_apply]
  have injJ : Function.Injective J.mulVec := by
    intro u v eq
    have h := congrArg T.mulVec eq
    simp only [Matrix.mulVec_mulVec,TJ,inclusion_apply] at h
    exact funext fun i ↦ by simpa using congrFun h i.succ
  have back (x : Vec E 4) (hx : x ∈ S) : (J.map ι).mulVec (N.mulVec x) = x :=
    injT ((lift _).trans ((plane x hx) ▸ (evalT x).symm))
  refine ⟨J,injJ,fun u v eq ↦ funext fun i ↦ ?_,Set.Subset.antisymm ?_ ?_⟩
  · have h := (lift u).symm.trans ((congrArg (T.map ι).mulVec eq).trans (lift v))
    simpa using congrFun h i.succ
  · intro x hx
    exact ⟨N.mulVec x,image ▸ Set.mem_image_of_mem _ hx,back x hx⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (show z ∈ N.mulVec '' S from image.symm ▸ hz)
    exact (back x hx).symm ▸ hx

end DimensionGrowth
