/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.FiniteFieldHyperplanePencils
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.DegreeDropHeight
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.MvPolynomial.Degrees

/-! The generic affine hyperplane preserves the total degree, over any
ground field. It suffices to specialize to one linear hyperplane passing
through a nonzero value of the highest homogeneous component. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- Independent intercept and slope parameters in an algebraic closure of
their rational function field over the original field. -/
def genericHyperplaneMap (k : Type) [Field k] (n : ℕ) :
    Poly k (n+1) →+* Alg (FractionRing (Poly k (n+1))) :=
  (algebraMap (FractionRing (Poly k (n+1))) _).comp (algebraMap _ _)

def genericHyperplaneSlice {k : Type} [Field k] {n : ℕ} (F : Poly k (n+1)) :
    Poly (Alg (FractionRing (Poly k (n+1)))) n :=
  let ι := genericHyperplaneMap k n
  parallelHyperplaneSlice (fun i ↦ ι (X i.succ)) (ι (X 0)) (map (ι.comp C) F)

private theorem parallelSlice_degree_le {R : Type} [CommRing R] {n : ℕ} (w : Vec R n)
    (t : R) (F : Poly R (n+1)) : (parallelHyperplaneSlice w t F).totalDegree ≤ F.totalDegree := by
  apply (totalDegree_aeval_le (D:=1) F ?_).trans_eq (mul_one _)
  intro i _
  cases i using Fin.cases with
  | zero =>
    exact (totalDegree_add ..).trans (max_le (by simp)
      (totalDegree_finsetSum_le (fun j _ ↦ (isHomogeneous_C_mul_X (w j) j).totalDegree_le)))
  | succ j => exact TauCeti.totalDegree_X_le j

/-- A specialization through a point off the top form and off x₁=0
already has full degree. Consequently so does the generic section. -/
theorem genericHyperplaneSlice_totalDegree {k : Type} [Field k] {n : ℕ} (F : Poly k ((n+1)+1)) :
    (genericHyperplaneSlice F).totalDegree = F.totalDegree := by
  classical
  by_cases nf : F = 0
  · simp [nf,genericHyperplaneSlice,parallelHyperplaneSlice]
  let S := Poly k ((n+1)+1)
  let j := algebraMap k (Alg k)
  let h := geometric F
  let D := F.totalDegree
  have dg : h.totalDegree = D := by
    simp only [h,D,geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective]
  have nh : h ≠ 0 := fun z ↦ nf (map_injective j j.injective (z.trans (map_zero _).symm))
  let J := homogeneousComponent D h
  have nj : J ≠ 0 := by
    change homogeneousComponent D h ≠ 0
    rw [←dg]
    exact leadingPart_ne_zero nh
  let pivot := (0 : Fin (n+1)).succ
  obtain ⟨x,out⟩ : ∃ x : Vec (Alg k) ((n+1)+1), eval x (J*X pivot) ≠ 0 := by
    by_contra! all
    exact (mul_ne_zero nj (X_ne_zero pivot)) (MvPolynomial.funext fun x ↦ (all x).trans (map_zero _).symm)
  rw [map_mul,eval_X] at out
  have xp := right_ne_zero_of_mul out
  let a := x 0 / x pivot
  let w : Vec (Alg k) (n+1) := Pi.single 0 a
  let L : Vec (Alg k) (n+1) →ₗ[Alg k] Vec (Alg k) ((n+1)+1) :=
    LinearMap.pi (Fin.cons (a • LinearMap.proj 0) (fun i ↦ LinearMap.proj i))
  have coords (z : Vec (Alg k) (n+1)) : L z = Fin.cons (a*z 0) z := by
    funext i; cases i using Fin.cases <;> rfl
  have val (z : Vec (Alg k) (n+1)) : eval z (linForm w) = a*z 0 := by
    simp [w,linForm,Pi.single_apply,ite_mul]
  have slice : parallelHyperplaneSlice w 0 h = linearPullback L h := MvPolynomial.funext fun z ↦ by
    rw [parallelHyperplaneSlice_eval,zero_add,val,eval_linearPullback,coords]
  have point : L (Fin.tail x) = x := by
    rw [coords,show a*(Fin.tail x) 0 = x 0 from div_mul_cancel₀ _ xp,Fin.cons_self_tail]
  have lower : D ≤ (parallelHyperplaneSlice w 0 h).totalDegree := by
    by_contra! low
    rw [slice] at low
    have z := homogeneousComponent_eq_zero (φ:=linearPullback L h) (n:=D) low
    rw [linearPullback_homogeneousComponent] at z
    have v := congrArg (eval (Fin.tail x)) z
    rw [eval_linearPullback,point,map_zero] at v
    exact (left_ne_zero_of_mul out) v
  let P := parallelHyperplaneSlice (fun i : Fin (n+1) ↦ (X i.succ : S)) (X 0) (map (C : k →+* S) F)
  have baseDegree : (map (C : k →+* S) F).totalDegree ≤ D := Finset.sup_mono (support_map_subset _ _)
  have upper : P.totalDegree ≤ D := (parallelSlice_degree_le ..).trans baseDegree
  let θ : S →+* Alg k := eval₂Hom j (Fin.cons 0 w)
  have cn : θ.comp (C : k →+* S) = j := by ext b; exact eval₂Hom_C j (Fin.cons 0 w) b
  have coordinate (i : Fin ((n+1)+1)) : θ (X i) = (Fin.cons 0 w : Vec (Alg k) ((n+1)+1)) i :=
    eval₂Hom_X' j (Fin.cons 0 w) i
  have spec : map θ P = parallelHyperplaneSlice w 0 h := by
    change map θ (parallelHyperplaneSlice _ _ (map _ F)) = _
    rw [parallelHyperplaneSlice_map,map_map,cn,coordinate,Fin.cons_zero]
    exact congrArg (fun v ↦ parallelHyperplaneSlice v 0 h) (funext fun i ↦ (coordinate i.succ).trans (Fin.cons_succ ..))
  have retained : D ≤ P.totalDegree := (spec ▸ lower).trans (Finset.sup_mono (support_map_subset θ P))
  let ι := genericHyperplaneMap k (n+1)
  have generic : map ι P = genericHyperplaneSlice F := by
    change map ι (parallelHyperplaneSlice _ _ (map _ F)) = _
    rw [parallelHyperplaneSlice_map,map_map]
    rfl
  have inj : Function.Injective ι := (algebraMap (FractionRing S) (Alg (FractionRing S))).injective.comp
    (IsFractionRing.injective S (FractionRing S))
  rw [←generic]
  exact (show (map ι P).totalDegree = P.totalDegree by simp only [totalDegree,support_map_of_injective _ inj]).trans
    (upper.antisymm retained)

end DimensionGrowth
