/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryLiftDescent
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedBoundaryHeight
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.SplittingField.IsSplittingField

/-! All roots of the actual boundary equation and one geometric lift
of each root can be realized in a single number field. The degree of
that field does not enter the discriminant constants. -/

@[expose] public noncomputable section
open NumberField Matrix Polynomial
open scoped Classical
namespace DimensionGrowth

def projectedInfinityPolynomial {K : Type} [Field K] (G : Poly K 3) : K[X] :=
  MvPolynomial.aeval ![0,X,1] G

theorem projectedInfinity_root {K E : Type} [Field K] [Field E] [Algebra K E] (G : Poly K 3) (x : E) :
    ((projectedInfinityPolynomial G).map (algebraMap K E)).IsRoot x ↔
      MvPolynomial.aeval ![0,x,1] G = 0 := by
  have natural : (aeval x).comp (MvPolynomial.aeval (R := K) ![0,X,1]) =
      MvPolynomial.aeval (R := K) ![0,x,1] := by
    ext i
    fin_cases i <;> simp
  rw [IsRoot.def,← eval₂_eq_eval_map]
  change aeval x (MvPolynomial.aeval ![0,X,1] G) = 0 ↔ _
  exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun natural G))

/-- In the affine plane convention used for counting, substitution
at infinity gives precisely the polynomial used in the factor-height
estimate, with no scalar change. -/
theorem projectedInfinity_homogenized {K : Type} [Field K] [NumberField K] (g : Poly (Integers K) 2) :
    projectedInfinityPolynomial (homogenized (MvPolynomial.map (algebraMap (Integers K) K) g) g.totalDegree) =
      planeBoundaryPolynomial g := by
  let φ := algebraMap (Integers K) K
  let f := MvPolynomial.map φ g
  let e := g.totalDegree
  have specialize (x : K) (H : Poly K 3) :
      (projectedInfinityPolynomial H).eval x = MvPolynomial.eval ![0,x,1] H := by
    have nat : (aeval x).comp (MvPolynomial.aeval (R := K) ![0,X,1]) = MvPolynomial.aeval (R := K) ![0,x,1] := by
      ext i; fin_cases i <;> simp
    exact DFunLike.congr_fun nat H
  apply Polynomial.funext
  intro x
  rw [specialize]
  change MvPolynomial.eval (Fin.cons (0:K) ![x,1]) (homogenized f e) = _
  rw [homogenized_atZero]
  have nat : (aeval x).comp (MvPolynomial.aeval (R := K) ![X,1]) = MvPolynomial.aeval (R := K) ![x,1] := by
    ext i; fin_cases i <;> simp
  have eq := DFunLike.congr_fun nat (MvPolynomial.map φ (MvPolynomial.homogeneousComponent e g))
  rw [boundary_map_homogeneousComponent] at eq
  change _ = eval x (MvPolynomial.aeval ![X,1] (MvPolynomial.map φ (MvPolynomial.homogeneousComponent e g)))
  rw [boundary_map_homogeneousComponent]
  exact eq.symm

/-- A height lower bound at the rational source boundary gives the
corresponding lower bound for every rational root of the image equation.
The loss is exactly the exponent loss of the chosen centre. -/
theorem projectedInfinity_rationalHeight {K : Type} [Field K] [NumberField K] (I : Ideal (Poly K 4))
    (hi : IsProjectiveIdeal I) (geom : primeGeometric I) (u : ℤ × ℤ) (G : Poly K 3)
    (projection : projectionGeometry I (boundaryCentreMatrix u) G)
    (separate : let S := spaceCurveBoundary (I.map (MvPolynomial.map (algebraMap K (Alg K))))
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        (projectedBoundaryPair u p.rep) 0*(projectedBoundaryPair u q.rep) 1 ≠
        (projectedBoundaryPair u p.rep) 1*(projectedBoundaryPair u q.rep) 0)
    {τ V D C : ℝ} (lt : τ ≤ 1) (pos : 0 ≤ V) (hD : 0 ≤ D)
    (lower : ∀ p ∈ spaceCurveBoundary I, V ≤ D*Height.mulHeight p.rep)
    (keep : ∀ p ∈ spaceCurveBoundary I, Height.mulHeight p.rep^(1-τ) ≤ C*Height.mulHeight (projectedBoundaryPair u p.rep))
    (x : K) (root : (projectedInfinityPolynomial G).IsRoot x) :
    V^(1-τ) ≤ (D^(1-τ)*C)*Height.mulHeight₁ x := by
  have on : MvPolynomial.eval (Fin.cons (0:K) ![x,1]) G = 0 := by
    apply (projectedInfinity_root (E := K) G x).mp
    simpa using root
  obtain ⟨_,_,_,p,hp,a,_,image⟩ := rationalBoundary_preimage I hi geom u G projection separate
    (y := ![x,1]) (fun h ↦ one_ne_zero (congrFun h 1)) on
  have height := keep p hp
  rw [image,Height.mulHeight_smul_eq_mulHeight _ a.ne_zero,← Height.mulHeight₁_eq_mulHeight] at height
  have power := Real.rpow_le_rpow pos (lower p hp) (sub_nonneg.mpr lt)
  rw [Real.mul_rpow hD (Height.mulHeight_pos _).le] at power
  exact power.trans ((mul_le_mul_of_nonneg_left height (Real.rpow_nonneg hD _)).trans_eq (mul_assoc ..).symm)

/-- Finite extension containing the roots and actual lifts of the
vectors (0,x,1), including when different factors have different
splitting fields. -/
theorem projectedBoundary_commonField {K : Type} [Field K] [NumberField K] (I : Ideal (Poly K 4))
    (u : ℤ × ℤ) (G : Poly K 3) (projection : projectionGeometry I (boundaryCentreMatrix u) G)
    (np : projectedInfinityPolynomial G ≠ 0) :
    ∃ L : IntermediateField K (Alg K), FiniteDimensional K L ∧
      let p := (projectedInfinityPolynomial G).map (algebraMap K L)
      p.Splits ∧ ∀ x : L, p.IsRoot x → ∃ w ∈ MvPolynomial.zeroLocus L I,
        intMap (boundaryCentreMatrix u) w = ![0,x,1] := by
  let E := Alg K
  let p := projectedInfinityPolynomial G
  let pE := p.map (algebraMap K E)
  let S := pE.roots.toFinset
  let A := boundaryCentreMatrix u
  have ne : pE ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap K E).injective).mpr np
  have pre (x : S) : ∃ w ∈ MvPolynomial.zeroLocus E I, intMap A w = ![0,(x.val:E),1] := by
    change ![0,(x.val:E),1] ∈ intMap A '' MvPolynomial.zeroLocus E I
    rw [projection.2.1]
    change MvPolynomial.eval _ (MvPolynomial.map (algebraMap K E) G) = 0
    rw [MvPolynomial.eval_map]
    exact (projectedInfinity_root G x.val).mp (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp x.property))
  choose w lies image using pre
  let D : Finset E := S ∪ Finset.univ.image (fun t : S × Fin 4 ↦ w t.1 t.2)
  let L := IntermediateField.adjoin K (D : Set E)
  have finite : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin
    (fun a _ ↦ Algebra.IsIntegral.isIntegral (R := K) a)
  have contains (x : E) (hx : x ∈ D) : x ∈ L := IntermediateField.subset_adjoin K _ hx
  have rootIn (x : E) (hx : x ∈ S) : x ∈ L := contains x (Finset.mem_union_left _ hx)
  let v (x : S) (j : Fin 4) : L := ⟨w x j,contains _ (Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(x,j),Finset.mem_univ _,rfl⟩))⟩
  let pL := p.map (algebraMap K L)
  have tower : L.val.toRingHom.comp (algebraMap K L) = algebraMap K E := RingHom.ext L.val.commutes
  have eq : pL.map L.val.toRingHom = pE := by rw [show pL = _ from rfl,Polynomial.map_map,tower]
  have split : pL.Splits := Splits.of_splits_map L.val.toRingHom (eq ▸ IsAlgClosed.splits _)
    (fun x hx ↦ ⟨⟨x,rootIn x (Multiset.mem_toFinset.mpr (eq ▸ hx))⟩,rfl⟩)
  refine ⟨L,finite,split,fun x root ↦ ?_⟩
  have hr : pE.IsRoot (x:E) := by
    rw [← eq]
    exact Polynomial.IsRoot.map L.val.toRingHom root
  let j : S := ⟨x,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ne).mpr hr)⟩
  refine ⟨v j,?_,?_⟩
  · intro g hg
    apply L.val.injective
    rw [map_zero]
    have nat := MvPolynomial.hom_eval₂ g (algebraMap K L) L.val.toRingHom (v j)
    rw [tower] at nat
    exact nat.trans (lies j g hg)
  · funext i
    apply L.val.injective
    have mapped := intMap_extend L.val.toRingHom A (v j)
    have vec : extendVec L.val.toRingHom (![0,x,1] : Vec L 3) = ![0,(x:E),1] := by
      funext l; fin_cases l <;> simp [extendVec]
    exact congrFun ((mapped.trans (image j)).trans vec.symm) i

end DimensionGrowth
