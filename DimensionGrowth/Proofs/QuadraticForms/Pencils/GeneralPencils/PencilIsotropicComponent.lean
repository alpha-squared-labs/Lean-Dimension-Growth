/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoPencilModel
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap

/-! A common totally isotropic four-space of a six-variable pencil
lifts to a linear component of the original singular locus. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {m n : ℕ}

private theorem cubic_evenDifference [NeZero (2:k)] [NeZero (3:k)] {F : Poly k n} (hom : F.IsHomogeneous 3) (v x : Vec k n) :
    eval (v+x) F+eval (v-x) F-2*eval v F = 2*eval x (polar F v) := by
  let D := Fintype.linearCombination k fun i ↦ pderiv i F
  have negDir : polar F (-x) = -polar F x := D.map_neg x
  have odd : eval (-x) F = -eval x F := by simpa [pow_succ] using hom.eval_smul (-1:k) x
  have even : eval (-x) (polar F v) = eval x (polar F v) := by
    simpa using (cubicPolar_homogeneous hom v).eval_smul (-1:k) x
  rw [sub_eq_add_neg v x,cubic_add_polars hom v x,cubic_add_polars hom v (-x),odd,even,negDir,map_neg]
  ring

namespace Pencil

/-- The two normal quadrics vanish on the same four-dimensional
tangential subspace. -/
@[expose] def hasIsotropicFour {k : Type} [Field k] (P : Pencil k m) : Prop :=
  ∃ W : Submodule k (Vec k m), finrank k W = 4 ∧ ∀ t w, w ∈ W → quad (P.matrix t) w = 0

/-- At a point of the fibre space, the entire gradient of the original
cubic is given by the two normal quadrics, also in the presence of
additional vertex coordinates. -/
theorem model_tangentPolar [NeZero (2:k)] [NeZero (3:k)] (P : Pencil k m) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (R : Vec k n →ₗ[k] (Vec k m × Vec k 2))
    (model : ∀ v, eval v F = quad (P.matrix (R v).2) (R v).1 +
      dot (fun i ↦ eval (R v).2 (P.b i)) (R v).1 + eval (R v).2 P.C)
    {x : Vec k n} (tangent : (R x).2 = 0) (v : Vec k n) :
    eval x (polar F v) = quad (P.matrix (R v).2) (R x).1 := by
  let f (a : Vec k m) (t : Vec k 2) := quad (P.matrix t) a + dot (fun i ↦ eval t (P.b i)) a + eval t P.C
  have second (a b : Vec k m) (t : Vec k 2) : f (a+b) t+f (a-b) t-2*f a t = 2*quad (P.matrix t) b := by
    let B := P.matrix t
    let l (i : Fin m) := eval t (P.b i)
    change ((a+b) ⬝ᵥ B *ᵥ (a+b) + l ⬝ᵥ (a+b) + eval t P.C) +
      ((a-b) ⬝ᵥ B *ᵥ (a-b) + l ⬝ᵥ (a-b) + eval t P.C) -
      2*(a ⬝ᵥ B *ᵥ a + l ⬝ᵥ a + eval t P.C) = 2*(b ⬝ᵥ B *ᵥ b)
    simp only [mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub]
    ring
  change ∀ u, eval u F = f (R u).1 (R u).2 at model
  have eq := cubic_evenDifference hom v x
  rw [model,model,model] at eq
  simp only [map_add,map_sub,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,tangent,add_zero,sub_zero] at eq
  rw [second] at eq
  exact mul_left_cancel₀ (NeZero.ne (2:k)) eq.symm

/-- A four-space on both quadrics gives a maximal linear component of
codimension four in the original coordinates. -/
theorem six_isotropicFour_spanCase {K : Type} [Field K] [CharZero K] {F : Poly K n}
    (hom : F.IsHomogeneous 3) (cod : singularCodim F 3) (P : Pencil (Alg K) 6)
    (model : P.hasModel (geometric F)) (W : Submodule (Alg K) (Vec (Alg K) 6))
    (size : finrank (Alg K) W = 4) (iso : ∀ t w, w ∈ W → quad (P.matrix t) w = 0) :
    spanCase F 4 := by
  let k := Alg K
  obtain ⟨R,onto,values⟩ := model
  let Q := ((W.mkQ).comp ((LinearMap.fst k (Vec k 6) (Vec k 2)).comp R)).prod
    ((LinearMap.snd k (Vec k 6) (Vec k 2)).comp R)
  have sur : Function.Surjective Q := by
    rintro ⟨a,t⟩
    obtain ⟨z,rfl⟩ := (LinearMap.range_eq_top.mp W.range_mkQ) a
    obtain ⟨v,hv⟩ := onto (z,t)
    exact ⟨v,by change (W.mkQ (R v).1,(R v).2)=_; rw [hv]⟩
  have image := W.finrank_quotient_add_finrank
  rw [size,finrank_fin_fun] at image
  have dim := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_prod,finrank_fin_fun,finrank_fin_fun] at dim
  have source := R.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_prod,finrank_fin_fun,finrank_fin_fun,finrank_fin_fun] at source
  obtain ⟨d,hd,ambient⟩ := cod
  have dr : finrank (Alg K) Q.ker = d := by omega
  have prime := (subspaceIdeal_dimension Q.ker (d:=d-1) (by omega)).1.2.1
  have closed : closedCone (Q.ker : Set (Vec k n)) :=
    ⟨subspace_zeroLocus Q.ker,fun c x hx ↦ Q.ker.smul_mem c hx⟩
  have inside : (Q.ker : Set (Vec k n)) ⊆ singularCone (geometric F) := by
    intro x hx
    have pair : (W.mkQ (R x).1,(R x).2) = 0 := hx
    have wx : (R x).1 ∈ W := (Submodule.Quotient.mk_eq_zero W).mp (congrArg Prod.fst pair)
    have tx : (R x).2 = 0 := congrArg Prod.snd pair
    have grad (v : Vec k n) : eval x (polar (geometric F) v) = 0 :=
      (P.model_tangentPolar (hom.map _) R values tx v).trans (iso _ _ wx)
    have zero : gradientAt (geometric F) x = 0 := funext fun i ↦ by
      simpa [polar,Pi.single_apply,gradientAt] using grad (Pi.single i 1)
    apply (cubicHessian_self_zero_iff (hom.map _) x).mp
    rw [cubicHessian_mul_self (hom.map _)]
    exact (congrArg ((2:k) • ·) zero).trans (smul_zero ..)
  refine ⟨(Q.ker : Set (Vec k n)),⟨closed,prime,inside,?_⟩,?_⟩
  · rw [subspace_affineDim,hd,dr]
  · rw [Submodule.span_eq]
    omega

end Pencil
end DimensionGrowth
