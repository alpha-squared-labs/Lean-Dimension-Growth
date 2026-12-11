/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveCoordinateChange
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedCurveFamily
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedOrdinaryQuartic
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffinePolynomialTests
import Mathlib.Algebra.MvPolynomial.Funext

/-! Identify the projective equations and the K-points of the auxiliary
components in the original chart and in the short tangent-lattice frame. -/

@[expose] public noncomputable section
open NumberField MvPolynomial Matrix
namespace DimensionGrowth

def firstToLastChart (K : Type) [Field K] (n : ℕ) : Vec K (n+1) ≃ₗ[K] Vec K (n+1) :=
  LinearEquiv.piCongrLeft' K (fun _ : Fin (n+1) ↦ K) (finRotate (n+1)).symm

theorem firstToLastChart_apply {K : Type} [Field K] {n : ℕ} (c : K) (z : Vec K n) :
    firstToLastChart K n (Fin.cons c z) = Fin.snoc z c := by
  rw [Fin.snoc_eq_cons_rotate]
  rfl

variable {K k : Type} [Field K] [NumberField K] [Field k] {red : 𝓞 K →+* k}
  {f : Poly (𝓞 K) 3} {a : Vec (𝓞 K) 3}

/-- Homogenization of the map from frame coordinates to original points.
The homogenizing variable is first in the source and last in the target. -/
def TangentResidueFrame.projectiveCoordinates (F : TangentResidueFrame red f a) :
    Vec K 4 ≃ₗ[K] Vec K 4 := by
  let h : Vec K 4 →ₗ[K] K := LinearMap.proj 0
  let t : Vec K 4 →ₗ[K] Vec K 3 := LinearMap.pi fun i ↦ LinearMap.proj i.succ
  let ι := algebraMap (𝓞 K) K
  let tailMap := h.smulRight (ι ∘ a) + F.ρ • (F.A.map ι).mulVecLin.comp t
  let L := h.vecCons tailMap
  have inj : Function.Injective L := by
    intro x y eq
    have head : x 0 = y 0 := congrFun eq 0
    have tail : Fin.tail x = Fin.tail y := by
      apply F.injective
      funext j
      have p := congrFun eq j.succ
      change x 0*ι (a j)+F.ρ*((F.A.map ι)*ᵥ Fin.tail x) j =
        y 0*ι (a j)+F.ρ*((F.A.map ι)*ᵥ Fin.tail y) j at p
      rw [head] at p
      exact mul_left_cancel₀ F.nz (add_left_cancel p)
    exact funext (Fin.cases head (congrFun tail))
  exact (LinearEquiv.ofBijective L ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩).trans
    (firstToLastChart K 3)

theorem TangentResidueFrame.projectiveCoordinates_chart (F : TangentResidueFrame red f a) (z : Vec K 3) :
    F.projectiveCoordinates (Fin.cons 1 z) = Fin.snoc (F.toOriginal z) 1 := by
  let ι := algebraMap (𝓞 K) K
  change firstToLastChart K 3 (Fin.cons (1:K) ((1:K) • (ι ∘ a) +
    F.ρ • ((F.A.map ι) *ᵥ Fin.tail (Fin.cons (1:K) z : Vec K 4)))) = _
  rw [firstToLastChart_apply,one_smul,Fin.tail_cons]
  rfl

theorem TangentResidueFrame.toOriginal_surjective (F : TangentResidueFrame red f a) :
    Function.Surjective F.toOriginal := by
  let ι := algebraMap (𝓞 K) K
  have onto : Function.Surjective (F.A.map ι).mulVecLin := LinearMap.injective_iff_surjective.mp F.injective
  intro x
  obtain ⟨z,hz⟩ := onto (F.ρ⁻¹ • (x - ι ∘ a))
  refine ⟨z,funext fun i ↦ ?_⟩
  change ι (a i) + F.ρ*((F.A.map ι).mulVecLin z) i = x i
  rw [hz,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ F.nz,one_mul]
  simp only [Function.comp_apply]
  abel

private theorem scaledPullback_homogeneous (F : TangentResidueFrame red f a) (g : Poly (𝓞 K) 3) :
    (scaledCubicPullback F.A F.ρ g).IsHomogeneous 3 := by
  let ι := algebraMap (𝓞 K) K
  let t : Vec K 4 →ₗ[K] Vec K 3 := LinearMap.pi fun i ↦ LinearMap.proj i.succ
  let h : Vec K 4 →ₗ[K] K := LinearMap.proj 0
  let L := h.vecCons (F.ρ • (F.A.map ι).mulVecLin.comp t)
  have eq : scaledCubicPullback F.A F.ρ g = linearPullback L (homogenized (map ι g) 3) := by
    apply MvPolynomial.funext
    intro x
    rw [scaledCubicPullback_eval,eval_linearPullback]
    rfl
  exact eq ▸ homogeneous_linearPullback L (homogenized_homogeneous _ _)

/-- The homogeneous equation used to measure boundary depth is the actual
pullback of the cubic whose auxiliary intersection supplied the curves. -/
theorem TangentResidueFrame.projectiveCoordinates_cubic (F : TangentResidueFrame red f a)
    (degree : f.totalDegree = 3) :
    let g := map (algebraMap (𝓞 K) K) f
    linearPullback F.projectiveCoordinates.toLinearMap (affineCubicClosure g 1 0) =
      scaledCubicPullback F.A F.ρ (affineTranslate a f) := by
  intro g
  let ι := algebraMap (𝓞 K) K
  let H := linearPullback F.projectiveCoordinates.toLinearMap (affineCubicClosure g 1 0)
  let J := scaledCubicPullback F.A F.ρ (affineTranslate a f)
  have dg : g.totalDegree = 3 := by
    simpa only [g,totalDegree,support_map_of_injective f RingOfIntegers.coe_injective] using degree
  have upper : (map ι (affineTranslate a f)).totalDegree ≤ 3 := by
    rw [affineTranslate_map,affineTranslate_degree]; exact dg.le
  have chart : firstChart 1 H = firstChart 1 J := by
    apply MvPolynomial.funext
    intro z
    rw [firstChart_eval,firstChart_eval,show H = _ from rfl,eval_linearPullback,
      LinearEquiv.coe_toLinearMap,F.projectiveCoordinates_chart,affineCubicClosure_chartValue _ dg,
      one_smul,add_zero,show J = _ from rfl,scaledCubicPullback_eval]
    change _ = eval (Fin.cons 1 (F.ρ • (F.A.map ι *ᵥ z))) (homogenized _ 3)
    rw [homogenized_atOne _ upper,affineTranslate_map,affineTranslate_eval,add_comm]
    rfl
  exact (homogenized_firstChart (homogeneous_linearPullback F.projectiveCoordinates.toLinearMap
    (affineCubicClosure_homogeneous g 1 0))).2.symm.trans
    ((congrArg (fun p ↦ homogenized p 3) chart).trans (homogenized_firstChart (scaledPullback_homogeneous F _)).2)

/-- Transfer the component and its actual affine chart together. -/
theorem TangentResidueFrame.curveInFrame (F : TangentResidueFrame red f a) (deg : f.totalDegree = 3)
    (I : Ideal (Poly K 4)) (δ : ℕ) (prime : IsProjectiveIdeal I) (degree : DimDegree I 1 δ)
    (inside : affineCubicClosure (map (algebraMap (𝓞 K) K) f) 1 0 ∈ I) :
    let J := linearChangeIdeal F.projectiveCoordinates I
    IsProjectiveIdeal J ∧ DimDegree J 1 δ ∧ (primeGeometric I → primeGeometric J) ∧
      scaledCubicPullback F.A F.ρ (affineTranslate a f) ∈ J ∧
      ∀ z, Fin.cons 1 z ∈ zeroLocus K J ↔ Fin.snoc (F.toOriginal z) 1 ∈ zeroLocus K I := by
  refine ⟨linearChangeIdeal_projective _ _ prime,linearChangeIdeal_dimDegree _ degree,
    linearChangeIdeal_geometric _,?_,fun z ↦ ?_⟩
  · rw [← F.projectiveCoordinates_cubic deg]
    exact (linearChangeIdeal_mem _ _ _).mpr inside
  · rw [linearChangeIdeal_points,F.projectiveCoordinates_chart]

end DimensionGrowth
