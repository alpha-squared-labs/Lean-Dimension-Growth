/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.OrdinarySpaceCurveProjection
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.DescentHeight
import Mathlib.FieldTheory.Galois.Infinite

/-! A rational boundary point of the projected curve lifts to the
original curve over K. The chosen separation of geometric boundary
points gives a singleton geometric fibre over each nonzero boundary
vector. Coordinatewise Galois descent then preserves the ground field. -/

public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth

private theorem projectedPair_smul {k : Type} [Field k] (u : ℤ × ℤ) (z : Vec k 3) (b : k) :
    projectedBoundaryPair u (b • z) = b • projectedBoundaryPair u z := by
  funext i
  fin_cases i <;> simp [projectedBoundaryPair,Pi.smul_apply] <;> ring

theorem boundaryLift_coordinates {k : Type} [Field k] (u : ℤ × ℤ) {z : Vec k 4} {y : Vec k 2}
    (image : intMap (boundaryCentreMatrix u) z = Fin.cons 0 y) :
    z 0 = 0 ∧ projectedBoundaryPair u (Fin.tail z) = y := by
  rw [boundaryCentreMatrix_apply] at image
  refine ⟨congrFun image 0,?_⟩
  funext i
  fin_cases i
  · exact congrFun image 1
  · exact congrFun image 2

/-- Record the projective boundary point of a lift and the same scalar
on its source representative and its projected pair. -/
theorem boundaryLift_projectivePoint {k : Type} [Field k] (I : Ideal (Poly k 4))
    (hi : IsProjectiveIdeal I) (u : ℤ × ℤ) (z : Vec k 4) (hz : z ∈ zeroLocus k I)
    {y : Vec k 2} (ny : y ≠ 0) (image : intMap (boundaryCentreMatrix u) z = Fin.cons 0 y) :
    ∃ p ∈ spaceCurveBoundary I, ∃ a : kˣ,
      p.rep = (a:k) • Fin.tail z ∧ projectedBoundaryPair u p.rep = (a:k) • y := by
  obtain ⟨z0,tail⟩ := boundaryLift_coordinates u image
  have nz : Fin.tail z ≠ 0 := fun h ↦ ny (by rw [← tail,h]; funext i; fin_cases i <;> simp [projectedBoundaryPair])
  let p := Projectivization.mk k (Fin.tail z) nz
  obtain ⟨a,scale⟩ := Projectivization.exists_smul_eq_mk_rep k (Fin.tail z) nz
  have rep : p.rep = (a:k) • Fin.tail z := scale.symm
  have eq : Fin.cons 0 p.rep = (a:k) • z := by
    funext i
    cases i using Fin.cases with
    | zero => simp [z0]
    | succ j => exact congrFun rep j
  have on : Fin.cons 0 p.rep ∈ zeroLocus k I := by
    rw [eq]; exact homogeneous_zeroLocus_smul I hi.1 hz (a:k)
  refine ⟨p,on,a,rep,?_⟩
  rw [rep,projectedPair_smul,tail]

theorem separatedBoundary_uniqueLift {k : Type} [Field k] (I : Ideal (Poly k 4)) (hi : IsProjectiveIdeal I)
    (u : ℤ × ℤ) (separate : ∀ p ∈ spaceCurveBoundary I, ∀ q ∈ spaceCurveBoundary I, p ≠ q →
      (projectedBoundaryPair u p.rep) 0*(projectedBoundaryPair u q.rep) 1 ≠
      (projectedBoundaryPair u p.rep) 1*(projectedBoundaryPair u q.rep) 0)
    {y : Vec k 2} (ny : y ≠ 0) {z w : Vec k 4} (hz : z ∈ zeroLocus k I) (hw : w ∈ zeroLocus k I)
    (ez : intMap (boundaryCentreMatrix u) z = Fin.cons 0 y) (ew : intMap (boundaryCentreMatrix u) w = Fin.cons 0 y) :
    z = w := by
  obtain ⟨p,hp,a,rp,ep⟩ := boundaryLift_projectivePoint I hi u z hz ny ez
  obtain ⟨q,hq,b,rq,eq⟩ := boundaryLift_projectivePoint I hi u w hw ny ew
  have same : p = q := by
    by_contra ne
    apply separate p hp q hq ne
    rw [ep,eq]; simp only [Pi.smul_apply,smul_eq_mul]; ring
  obtain ⟨i,ni⟩ := Function.ne_iff.mp ny
  have scalars : (a:k) = b := mul_right_cancel₀ ni (congrFun (ep.symm.trans (same ▸ eq)) i)
  have tail : Fin.tail z = Fin.tail w := by
    rw [scalars] at rp
    exact (smul_right_injective _ b.ne_zero) (rp.symm.trans (same ▸ rq))
  funext j
  cases j using Fin.cases with
  | zero => exact (boundaryLift_coordinates u ez).1.trans (boundaryLift_coordinates u ew).1.symm
  | succ j => exact congrFun tail j

/-- Every rational nonzero boundary image vector has a K-rational lift.
The conclusion also records the rational projective point in the height
retention statement for the same centre. -/
theorem rationalBoundary_preimage {K : Type} [Field K] [CharZero K] (I : Ideal (Poly K 4))
    (hi : IsProjectiveIdeal I) (geom : primeGeometric I) (u : ℤ × ℤ) (G : Poly K 3)
    (projection : projectionGeometry I (boundaryCentreMatrix u) G)
    (separate : let S := spaceCurveBoundary (I.map (MvPolynomial.map (algebraMap K (Alg K))))
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        (projectedBoundaryPair u p.rep) 0*(projectedBoundaryPair u q.rep) 1 ≠
        (projectedBoundaryPair u p.rep) 1*(projectedBoundaryPair u q.rep) 0)
    {y : Vec K 2} (ny : y ≠ 0) (on : eval (Fin.cons 0 y) G = 0) :
    ∃ z ∈ zeroLocus K I, intMap (boundaryCentreMatrix u) z = Fin.cons 0 y ∧
      ∃ p ∈ spaceCurveBoundary I, ∃ a : Kˣ,
        p.rep = (a:K) • Fin.tail z ∧ projectedBoundaryPair u p.rep = (a:K) • y := by
  let E := Alg K
  let ι := algebraMap K E
  let v : Vec E 2 := ι ∘ y
  let A := boundaryCentreMatrix u
  have liftY : Fin.cons (0:E) v = ι ∘ Fin.cons (0:K) y := by
    funext j; cases j using Fin.cases <;> simp [v]
  have nv : v ≠ 0 := fun h ↦ ny (funext fun j ↦ ι.injective ((congrFun h j).trans ι.map_zero.symm))
  obtain ⟨z,hz,ez⟩ : Fin.cons (0:E) v ∈ intMap A '' zeroLocus E I := by
    rw [projection.2.1]
    change eval _ (MvPolynomial.map ι G) = 0
    rw [liftY,eval_map]
    exact (hom_eval₂ G (RingHom.id K) ι (Fin.cons 0 y)).symm.trans
      (by simpa using congrArg ι on)
  let J := I.map (MvPolynomial.map ι)
  have extLocus : zeroLocus E J = zeroLocus E I := zeroLocus_extend_coefficients I
  have fixed (j : Fin 4) : z j ∈ Set.range ι := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed ..).mpr
    intro σ
    have onConj : σ ∘ z ∈ zeroLocus E I := by
      intro f hf
      have natural := (hom_eval₂ f ι σ.toAlgHom.toRingHom z).symm
      rw [show σ.toAlgHom.toRingHom.comp ι = ι from σ.toAlgHom.comp_algebraMap] at natural
      exact natural.trans ((congrArg σ (hz f hf)).trans σ.map_zero)
    have proj : intMap A (σ ∘ z) = Fin.cons 0 v := by
      rw [← show extendVec σ.toAlgHom.toRingHom z = σ ∘ z from rfl,← intMap_extend,ez,liftY]
      exact funext fun i ↦ σ.commutes _
    exact congrFun (separatedBoundary_uniqueLift J (projectiveIdeal_geometric_extension I hi geom)
      u separate nv (extLocus ▸ onConj) (extLocus ▸ hz) proj ez) j
  choose w hw using fixed
  have orig : ι ∘ w = z := funext hw
  have lies : w ∈ zeroLocus K I := by
    intro f hf
    apply ι.injective
    rw [map_zero]
    have natural := hom_eval₂ f (RingHom.id K) ι w
    rw [RingHom.comp_id] at natural
    exact natural.trans (by change eval₂ ι (ι ∘ w) f = 0; rw [orig]; exact hz f hf)
  have image : intMap A w = Fin.cons (0:K) y := by
    funext i
    apply ι.injective
    exact congrFun ((intMap_extend ι A w).trans ((congrArg (intMap A) orig).trans (ez.trans liftY))) i
  exact ⟨w,lies,image,boundaryLift_projectivePoint I hi u w lies ny image⟩

end DimensionGrowth
