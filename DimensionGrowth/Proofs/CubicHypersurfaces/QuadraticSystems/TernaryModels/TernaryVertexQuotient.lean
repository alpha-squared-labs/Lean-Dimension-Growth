/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeCentre
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernarySectionOpen
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! A ternary vertex quotient split by three original coordinate axes.
The quotient may have large coefficients. Only its section is used for
the choice of original box coordinates. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {n m : ℕ}

/-- Absolute irreducibility descends to the equation on a split quotient. -/
theorem splitQuotient_geoForm (Q : Vec k n →ₗ[k] Vec k m) (J : Vec k m →ₗ[k] Vec k n)
    (split : ∀ x, Q (J x) = x) {F : Poly k n} {G : Poly k m} {d : ℕ} (geo : geoForm d F)
    (hom : G.IsHomogeneous d) (eq : F = linearPullback Q G) : geoForm d G := by
  let ι := algebraMap k (Alg k)
  let A := Q.toMatrix'.map ι
  let S := J.toMatrix'.map ι
  have comp : Q.comp J = LinearMap.id := LinearMap.ext split
  have original : Q.toMatrix' * J.toMatrix' = 1 := by rw [← LinearMap.toMatrix'_comp,comp]; simp
  have matrices : A * S = 1 := by
    rw [show A*S = (Q.toMatrix' * J.toMatrix').map ι from (Matrix.map_mul ..).symm,original]
    simp
  let φ := linearPullback A.mulVecLin
  let ψ := linearPullback S.mulVecLin
  have retract (P : Poly (Alg k) m) : ψ (φ P) = P := by
    apply MvPolynomial.funext
    intro x
    simp only [ψ,φ,eval_linearPullback,mulVecLin_apply,Matrix.mulVec_mulVec,matrices,one_mulVec]
  have lifted : φ (geometric G) = geometric F := by rw [eq]; exact (linearPullback_baseChange ι Q G).symm
  have reflect (P : Poly (Alg k) m) (u : IsUnit (φ P)) : IsUnit P := retract P ▸ u.map ψ
  refine ⟨hom,fun u ↦ geo.2.not_isUnit (lifted ▸ u.map φ),?_⟩
  intro a b hab
  have h : geometric F = φ a * φ b := by rw [←lifted,hab,map_mul]
  exact (geo.2.isUnit_or_isUnit h).imp (reflect a) (reflect b)

/-- The directional derivatives of a linear pullback lie in the span of
the pullbacks of the directional derivatives of the original equation. -/
theorem effective_pullback_le_effective (Q : Vec k n →ₗ[k] Vec k m) (G : Poly k m) :
    effective (linearPullback Q G) ≤ effective G := by
  classical
  let V := Submodule.span k (Set.range fun j ↦ pderiv j G)
  let : Module.Finite k V := Module.Finite.span_of_finite k (Set.finite_range _)
  let W := V.map (linearPullback Q).toLinearMap
  have le : Submodule.span k (Set.range fun i ↦ pderiv i (linearPullback Q G)) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    let x : Vec k n := Pi.single i 1
    have one : polar (linearPullback Q G) x = pderiv i (linearPullback Q G) := by
      simp [x,polar,Pi.single_apply,ite_smul]
    change pderiv i (linearPullback Q G) ∈ W
    rw [← one,polar_linearPullback]
    simp only [polar,map_sum,map_smul]
    exact W.sum_mem fun j _ ↦ W.smul_mem _ ⟨_, Submodule.subset_span ⟨j,rfl⟩, rfl⟩
  exact (Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ V)

theorem effective_pullback_le (Q : Vec k n →ₗ[k] Vec k m) (G : Poly k m) :
    effective (linearPullback Q G) ≤ m :=
  (effective_pullback_le_effective Q G).trans (effective_le_variables G)

def ternaryCoordinateSection (a : Fin 3 → Fin n) : Vec k 3 →ₗ[k] Vec k n :=
  ternaryFrameMap (fun i ↦ Pi.single (a i) (1:k))

/-- Three independent columns of the polar map split a rank-three
quotient. The polynomial identity is obtained by translation along its
kernel, over the original characteristic-zero field. -/
theorem ternaryVertexQuotient [CharZero k] (F : Poly k n) (rank : effective F = 3) :
    ∃ (a : Fin 3 → Fin n) (Q : Vec k n →ₗ[k] Vec k 3),
      (∀ x, Q (ternaryCoordinateSection a x) = x) ∧
      F = linearPullback Q (linearPullback (ternaryCoordinateSection a) F) := by
  classical
  let p (j) := pderiv j F
  obtain ⟨κ,c,hc,span,ind⟩ := exists_linearIndependent' k p
  let _ : Fintype κ := Fintype.ofInjective c hc
  have card : Fintype.card κ = 3 := (finrank_span_eq_card ind).symm.trans (span ▸ rank)
  let e := (Fintype.equivFinOfCardEq card).symm
  let a (i : Fin 3) := c (e i)
  let q (i : Fin 3) := p (a i)
  have hi : LinearIndependent k q := ind.comp e e.injective
  let D := Fintype.linearCombination k p
  let E := Fintype.linearCombination k q
  have ranges : LinearMap.range E = LinearMap.range D := by
    rw [Fintype.range_linearCombination,Fintype.range_linearCombination,← span]
    apply congrArg (Submodule.span k)
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨e i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨e.symm i,by simp [q,a]⟩
  have inj : Function.Injective E := linearIndependent_iff_injective_fintypeLinearCombination.mp hi
  let V := LinearEquiv.ofInjective E inj
  let d := D.codRestrict (LinearMap.range E) (fun x ↦ ranges ▸ LinearMap.mem_range_self D x)
  let Q := V.symm.toLinearMap.comp d
  let J := ternaryCoordinateSection (k := k) a
  have back (x) : E (Q x) = D x := congrArg Subtype.val (V.apply_symm_apply (d x))
  have col (i : Fin 3) : D (Pi.single (a i) 1) = q i := by
    simp [D,q,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]
  have sectionPolar (x : Vec k 3) : D (J x) = E x := by
    have hJ : J x = ∑ i, x i • Pi.single (a i) (1:k) := by
      funext j
      simp only [J,ternaryCoordinateSection,ternaryFrameMap,mulVecLin_apply,mulVec,dotProduct,
        transpose_apply,Matrix.of_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm ..
    rw [hJ,map_sum]
    simp only [map_smul,col,E,Fintype.linearCombination_apply]
  refine ⟨a,Q,fun x ↦ inj ((back _).trans (sectionPolar x)),?_⟩
  apply MvPolynomial.funext
  intro x
  let w := x - J (Q x)
  have hw : w ∈ vertex F := by
    change D (x-J (Q x)) = 0
    rw [map_sub,sectionPolar,back,sub_self]
  have shift := eval_add_vertex F hw (J (Q x)) 1
  rw [one_smul,show J (Q x)+w = x by dsimp only [w]; abel] at shift
  simpa only [eval_linearPullback] using shift

end DimensionGrowth
