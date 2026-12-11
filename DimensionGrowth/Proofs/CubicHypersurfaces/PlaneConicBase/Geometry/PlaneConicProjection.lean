/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.TernaryConic
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChow
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext

/-! Recovering a plane conic from a linear projection onto a geometrically
irreducible ternary quadric. Both its scheme-theoretic smoothness test
and the incidence equation are expressed in the original coordinates. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem dot_gradient_pullback {k : Type} [Field k] {m n : ℕ}
    (L : Vec k m →ₗ[k] Vec k n) (F : Poly k n) (z b : Vec k m) :
    dot b (gradientAt (linearPullback L F) z) = dot (L b) (gradientAt F (L z)) := by
  rw [← L.toMatrix'_mulVec b]
  simp only [dot, Matrix.mulVec, dotProduct, Finset.sum_mul, gradientAt_linearPullback, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- A projection from a plane onto a spanning ternary quadric is a
linear isomorphism on the entire vector plane. -/
theorem projectedConic_planeBijective {k : Type} [Field k] [IsAlgClosed k]
    (S : Set (Vec k 4)) (y : Vec k 4) (ny : y ≠ 0) (L : Vec k 4 →ₗ[k] Vec k 3)
    (Q : Poly k 3) (hom : Q.IsHomogeneous 2) (irr : Irreducible Q)
    (plane : ∀ z ∈ S, dot y z = 0) (image : L '' S = {x | eval x Q = 0}) :
    Function.Bijective (L.comp (LinearMap.ker (dotProductEquiv k (Fin 4) y)).subtype) := by
  let f := dotProductEquiv k (Fin 4) y
  let V := LinearMap.ker f
  let R := L.comp V.subtype
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero (show f ≠ 0 from (dotProductEquiv k _).map_ne_zero_iff.mpr ny)
  rw [finrank_fin_fun] at dim
  have onto : Function.Surjective R := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← irreducibleHypersurface_span hom irr (by decide), ← image]
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨z,plane z hz⟩, rfl⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := R)
    (show finrank k V = finrank k (Vec k 3) by rw [finrank_fin_fun]; change finrank k (LinearMap.ker f) = 3; omega)).mpr onto,onto⟩

/-- On a plane containing a cone whose image is an entire irreducible
ternary quadric, the two original equations have independent gradients
at every nonzero common zero. -/
theorem projectedPlaneConic_geometry {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (S : Set (Vec k 4)) (y : Vec k 4) (ny : y ≠ 0) (L : Vec k 4 →ₗ[k] Vec k 3)
    (Q : Poly k 3) (hom : Q.IsHomogeneous 2) (irr : Irreducible Q)
    (plane : ∀ z ∈ S, dot y z = 0) (image : L '' S = {x | eval x Q = 0}) :
    let G := linearPullback L Q
    S = {z | dot y z = 0 ∧ eval z G = 0} ∧
    (∃ z, dot y z = 0 ∧ eval z G ≠ 0) ∧
    ∀ z ∈ S, z ≠ 0 → LinearIndependent k ![y, gradientAt G z] := by
  let V := LinearMap.ker (dotProductEquiv k (Fin 4) y)
  let R := L.comp V.subtype
  obtain ⟨inject,onto⟩ := projectedConic_planeBijective S y ny L Q hom irr plane image
  have forward (z) (hz : z ∈ S) : eval z (linearPullback L Q) = 0 := by
    rw [eval_linearPullback]
    exact (show L z ∈ {x | eval x Q = 0} from image ▸ Set.mem_image_of_mem _ hz)
  constructor
  · refine Set.Subset.antisymm ?_ ?_
    · exact fun z hz ↦ ⟨plane z hz, forward z hz⟩
    rintro z ⟨yz,qz⟩
    have inImage : L z ∈ L '' S := image.symm ▸ (show L z ∈ {x | eval x Q = 0} from (eval_linearPullback L z Q).symm.trans qz)
    obtain ⟨u,hu,eq⟩ := inImage
    have same := inject (show R ⟨u,plane u hu⟩ = R ⟨z,yz⟩ from eq)
    have uz : u = z := congrArg Subtype.val same
    exact uz ▸ hu
  constructor
  · obtain ⟨p,np⟩ : ∃ p, eval p Q ≠ 0 := by
      by_contra! every
      exact irr.ne_zero (MvPolynomial.funext fun p ↦ (every p).trans (map_zero _).symm)
    obtain ⟨z,rz⟩ := onto p
    exact ⟨z,z.property,fun h ↦ np (rz ▸ (eval_linearPullback L z Q).symm.trans h)⟩
  · intro z hz nz
    rw [LinearIndependent.pair_symm_iff]
    refine linearIndependent_fin2.mpr ⟨ny,?_⟩
    intro a eq
    change a • y = gradientAt (linearPullback L Q) z at eq
    have grad (i : Fin 3) : gradientAt Q (L z) i = 0 := by
      obtain ⟨u,ru⟩ := onto (Pi.single i 1)
      have id := dot_gradient_pullback L Q z u
      rw [← eq,show L u = Pi.single i 1 from ru] at id
      change dotProduct (u : Vec k 4) (a • y) = dotProduct (Pi.single i 1) _ at id
      rw [dotProduct_smul,dotProduct_comm (u : Vec k 4) y,show dotProduct y u = 0 from u.property,smul_zero] at id
      simpa [dotProduct,Pi.single_apply,ite_mul] using id.symm
    have zero := irreducibleTernaryQuadric_smooth hom irr (L z) grad
    have atOrigin := inject (show R ⟨z,plane z hz⟩ = R 0 from zero.trans R.map_zero.symm)
    exact nz (congrArg Subtype.val atOrigin)

end DimensionGrowth
