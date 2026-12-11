/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointFamily
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Recovering the geometric block from the polynomial identity that
the quadratic phase is affine linear in the designated free variables.
The complementary quadratic block and its rank need not be given. -/

@[expose] public noncomputable section
open Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {n f h : ℕ}

private def endpointDualCoordinates (e : Vec k n ≃ₗ[k] (Vec k f × Vec k h)) :
    Vec k n ≃ₗ[k] (Vec k f × Vec k h) :=
  let split := ((dotProductEquiv k (Fin f)).prodCongr (dotProductEquiv k (Fin h))).trans
    (Module.dualProdDualEquivDual k (Vec k f) (Vec k h))
  ((dotProductEquiv k (Fin n)).trans e.symm.dualMap).trans split.symm

/-- An affine-linear free polynomial identity forces a zero free-free
block, transpose cross blocks, and the concrete formula for the
free-coordinate coefficient. -/
theorem quadraticFreePhase_blocks (A : Mat k n) (symm : A.IsSymm) (v : Vec k n)
    (e : Vec k n ≃ₗ[k] (Vec k f × Vec k h)) (C : Vec k h → Vec k f) (g : Vec k h → k)
    (two : (2:k) ≠ 0)
    (form : ∀ a y, quad A (e.symm (a,y)) + dot v (e.symm (a,y)) = dot a (C y) + g y) :
    ∃ (P : Vec k n ≃ₗ[k] (Vec k f × Vec k h)) (M : Matrix (Fin f) (Fin h) k) (D : Mat k h),
      (∀ a y, P (A *ᵥ e.symm (a,y)) = (M *ᵥ y,Mᵀ *ᵥ a + D *ᵥ y)) ∧
      ∀ y, C y = (2:k) • (M *ᵥ y) + (P v).1 := by
  let P := endpointDualCoordinates e
  let U (a : Vec k f) := e.symm (a,0)
  let T (y : Vec k h) := e.symm (0,y)
  let phase (x : Vec k n) := quad A x + dot v x
  have dualU (c : Vec k n) (i : Fin f) : (P c).1 i = dot c (U (Pi.single i 1)) := rfl
  have dualT (c : Vec k n) (i : Fin h) : (P c).2 i = dot c (T (Pi.single i 1)) := rfl
  have gzero : g 0 = 0 := by
    have eq := form 0 0
    simpa only [show e.symm (0,0) = 0 from e.symm.map_zero,quad,Matrix.mulVec_zero,
      dot,Pi.zero_apply,zero_mul,mul_zero,Finset.sum_const_zero,add_zero,zero_add] using eq.symm
  have pu (a : Vec k f) : phase (U a) = dot a (C 0) := (form a 0).trans (by rw [gzero,add_zero])
  have uu (a b : Vec k f) : U a + U b = U (a+b) := by
    change e.symm (a,0) + e.symm (b,0) = _
    rw [←map_add,show ((a,0)+(b,0) : Vec k f × Vec k h) = (a+b,0) by simp]
  have ut (a : Vec k f) (y : Vec k h) : U a + T y = e.symm (a,y) := by
    change e.symm (a,0) + e.symm (0,y) = _
    rw [←map_add]; simp
  have sym (a b : Vec k n) : dot (A *ᵥ a) b = dot (A *ᵥ b) a :=
    (dotProduct_comm _ _).trans ((symm.dotProduct_mulVec_comm (x := b) (y := a)).trans (dotProduct_comm _ _))
  have polar (a b : Vec k n) : phase (a+b)-phase b = phase a + (2:k)*dot (A *ᵥ a) b := by
    change ((a+b) ⬝ᵥ (A *ᵥ (a+b)) + v ⬝ᵥ (a+b))-(b ⬝ᵥ (A *ᵥ b) + v ⬝ᵥ b) =
      (a ⬝ᵥ (A *ᵥ a) + v ⬝ᵥ a) + 2*((A *ᵥ a) ⬝ᵥ b)
    rw [Matrix.mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_add,
      symm.dotProduct_mulVec_comm (x := a) (y := b),dotProduct_comm (A *ᵥ a) b]
    ring
  have iso (a b : Vec k f) : dot (A *ᵥ U a) (U b) = 0 := by
    have eq := polar (U a) (U b)
    rw [uu,pu,pu,pu,show dot (a+b) (C 0) = dot a (C 0)+dot b (C 0) from add_dotProduct ..] at eq
    exact (mul_eq_zero.mp (show (2:k)*dot (A *ᵥ U a) (U b) = 0 by linear_combination -eq)).resolve_left two
  let L := P.toLinearMap.comp (A.mulVecLin.comp e.symm.toLinearMap)
  let F := LinearMap.fst k (Vec k f) (Vec k h)
  let G := LinearMap.snd k (Vec k f) (Vec k h)
  let I := LinearMap.inl k (Vec k f) (Vec k h)
  let J := LinearMap.inr k (Vec k f) (Vec k h)
  let M := (F.comp (L.comp J)).toMatrix'
  let D := (G.comp (L.comp J)).toMatrix'
  let B := (G.comp (L.comp I)).toMatrix'
  have tr : B = Mᵀ := by
    ext i j
    change (P (A *ᵥ U (Pi.single j 1))).2 i = (P (A *ᵥ T (Pi.single i 1))).1 j
    rw [dualT,dualU,sym]
  have onY (y : Vec k h) : M *ᵥ y = (P (A *ᵥ T y)).1 := LinearMap.toMatrix'_mulVec _ _
  have ax (a : Vec k f) : L (a,0) = (0,Mᵀ *ᵥ a) := by
    refine Prod.ext (funext fun i ↦ (dualU _ i).trans (iso a _)) ?_
    rw [←tr]
    exact (LinearMap.toMatrix'_mulVec (G.comp (L.comp I)) a).symm
  have ay (y : Vec k h) : L (0,y) = (M *ᵥ y,D *ᵥ y) :=
    Prod.ext (onY y).symm (LinearMap.toMatrix'_mulVec (G.comp (L.comp J)) y).symm
  refine ⟨P,M,D,fun a y ↦ ?_,fun y ↦ ?_⟩
  · change L (a,y) = _
    rw [show (a,y) = (a,0)+(0,y) by simp,map_add,ax,ay]
    simp
  · funext i
    let u : Vec k f := Pi.single i 1
    have above : phase (U u+T y)-phase (T y) = C y i := by
      rw [ut,show phase (e.symm (u,y)) = _ from form u y,show phase (T y) = _ from form 0 y,
        show dot u (C y) = C y i from single_one_dotProduct ..,show dot 0 (C y) = 0 from zero_dotProduct _,zero_add,add_sub_cancel_right]
    have zero : quad A (U u) = 0 := (dotProduct_comm ..).trans (iso u u)
    have pure : phase (U u) = dot v (U u) := by
      change quad A (U u) + _ = _
      rw [zero,zero_add]
    have cross : (M *ᵥ y) i = dot (A *ᵥ T y) (U u) := (congrFun (onY y) i).trans (dualU _ i)
    have eq := above.symm.trans (polar (U u) (T y))
    rw [pure,sym (U u) (T y),←cross,←dualU v i] at eq
    exact eq.trans (add_comm ..)

/-- It suffices to give the actual affine-linear geometric phase and its
zero coefficient locus. All matrix block and fibre data are recovered. -/
theorem geometricQuadraticFibre_of_freePhase (A : Mat k (f+h)) (symm : A.IsSymm)
    (v : Vec k (f+h)) (e : Vec (Alg k) (f+h) ≃ₗ[Alg k] (Vec (Alg k) f × Vec (Alg k) h))
    (C : Vec (Alg k) h → Vec (Alg k) f) (g : Vec (Alg k) h → Alg k) (two : (2:k) ≠ 0)
    (form : ∀ a y, quad (A.map (algebraMap k (Alg k))) (e.symm (a,y)) +
      dot (extendVec (algebraMap k (Alg k)) v) (e.symm (a,y)) = dot a (C y)+g y) :
    geometricQuadraticFibre A v {y | C y = 0} := by
  let ι := algebraMap k (Alg k)
  have nt : (2:Alg k) ≠ 0 := by simpa only [map_ofNat,map_ne_zero] using (map_ne_zero ι).mpr two
  obtain ⟨P,M,D,blocks,coeff⟩ := quadraticFreePhase_blocks (A.map ι) (symm.map _) (extendVec ι v) e C g nt form
  refine ⟨e,P,M,D,blocks,?_⟩
  ext y
  change C y = 0 ↔ M *ᵥ y = (-(2:Alg k)⁻¹) • (P (extendVec ι v)).1
  rw [coeff,add_eq_zero_iff_eq_neg]
  constructor
  · intro eq
    have eq' := congrArg (fun u : Vec (Alg k) f ↦ (2:Alg k)⁻¹ • u) eq
    simpa [smul_smul,nt] using eq'
  · intro eq
    rw [eq,smul_smul]
    simp [nt]

end DimensionGrowth
