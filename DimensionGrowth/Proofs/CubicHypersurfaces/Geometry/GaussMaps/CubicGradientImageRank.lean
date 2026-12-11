/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeConormalRank
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GaussRatios

/-! At a generic smooth point of a cubic component, independent
coordinates of its gradient give independent differentials. The
cubic equation gives one nonzero relation on the Hessian image. -/

public noncomputable section
open Module MvPolynomial Matrix KaehlerDifferential
namespace DimensionGrowth

variable {k L : Type} [Field k] [Field L] [Algebra k L] [CharZero k] {n : ℕ}

/-- On the cubic, a nonzero gradient in the image of the Hessian is
killed by differentiation of the equation. Consequently the affine
gradient image has at most r−1 independent coordinates at rank r. -/
theorem independentCubicGradients_lt_hessian {F : Poly k n} (hom : F.IsHomogeneous 3)
    (x : Vec L n) (zero : aeval x F=0) (active : (fun i ↦ aeval x (pderiv i F)) ≠ 0)
    {d : ℕ} (a : Fin d → Fin n) (ind : AlgebraicIndependent k (fun j ↦ aeval x (pderiv (a j) F))) :
    d < (hessian (map (algebraMap k L) F) x).rank := by
  classical
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let G := map (algebraMap k L) F
  let H := hessian G x
  let g := gradientAt G x
  have val (i) : g i=aeval x (pderiv i F) := gradientAt_map F x i
  have ng : g ≠ 0 := fun eq ↦ active ((funext val).symm.trans eq)
  let A := H.mulVecLin.range
  let differential := Fintype.linearCombination L fun i ↦ D k L (x i)
  let T := differential.comp A.subtype
  have twice : H *ᵥ x=(2:L) • g := cubicHessian_mul_self (hom.map _) x
  have gker : differential g=0 := by
    change ∑ i, g i • D k L (x i)=0
    simp_rw [val]
    rw [←differential_aeval_coordinates,zero,map_zero]
  have lost : LinearMap.ker T ≠ ⊥ := by
    have w : H *ᵥ x∈A := ⟨x,rfl⟩
    intro trivial
    have mem : (⟨H *ᵥ x,w⟩ : A) ∈ T.ker := by
      change differential (H *ᵥ x)=0
      rw [twice,map_smul,gker,smul_zero]
    rw [trivial,Submodule.mem_bot] at mem
    have : (2:L) • g=0 := twice.symm.trans (congrArg Subtype.val mem)
    exact ng ((smul_eq_zero.mp this).resolve_left (by norm_num))
  have image : Submodule.span L (Set.range (fun j ↦ D k L (aeval x (pderiv (a j) F)))) ≤ T.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have col : H.col (a j)∈A := ⟨Pi.single (a j) 1, H.mulVec_single_one _⟩
    refine ⟨⟨H.col (a j),col⟩,?_⟩
    change differential (H.col (a j)) = D k L (aeval x (pderiv (a j) F))
    rw [differential_aeval_coordinates]
    change (∑ i, H i (a j) • D k L (x i))=_
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun c ↦ c • D k L (x i)) (by
      simp only [H,G,hessian,pderiv_map,eval_map,aeval_def,Matrix.of_apply])
  have bound := Submodule.finrank_mono image
  rw [finrank_span_eq_card (independentCoordinate_differentials ind),Fintype.card_fin] at bound
  have kerPos := Submodule.one_le_finrank_iff.mpr lost
  have ranks := T.finrank_range_add_finrank_ker
  change finrank L T.range + finrank L T.ker = finrank L H.mulVecLin.range at ranks
  rw [Matrix.finrank_range_mulVecLin] at ranks
  change d<H.rank
  omega

end DimensionGrowth
