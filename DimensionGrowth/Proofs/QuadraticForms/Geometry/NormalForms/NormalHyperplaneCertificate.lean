/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.NormalSectionSingularPoints
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldSectionCertificate
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceGeometry
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import Mathlib.Algebra.MvPolynomial.Funext

/-! The abnormal hyperplanes have a single equation of bounded
degree in the original normal coordinates. A smooth plane cubic in a
section certifies both integrality and the required singular codimension. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

omit [IsAlgClosed k] in
theorem smoothTernaryFrame_injective {s : ℕ} {G : Poly k s} (hom : G.IsHomogeneous 3)
    (T : Vec k 3 →ₗ[k] Vec k s) (smooth : ∀ u ∈ singularCone (linearPullback T G), u = 0) :
    Function.Injective T := by
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro x hx
  apply smoothTernary_polar_injective (homogeneous_linearPullback T hom) smooth
  change polar (linearPullback T G) x = polar (linearPullback T G) 0
  rw [polar_linearPullback,polar_linearPullback,hx,map_zero T]

/-- Projection away from a smooth ternary section is finite on the
singular cone. The bound is in the full section coordinates. -/
theorem cubicNormal_of_smoothTernary {s : ℕ} {G : Poly k s} (hom : G.IsHomogeneous 3)
    (T : Vec k 3 →ₗ[k] Vec k s) (smooth : ∀ u ∈ singularCone (linearPullback T G), u = 0) :
    Irreducible G ∧ dimAtMost (singularCone G) (s-3:ℕ) := by
  refine ⟨cubic_irreducible_of_linearSection T hom (smoothTernaryCubic_irreducible
    (homogeneous_linearPullback T hom) (fun _ h ↦ smooth _ h)),?_⟩
  have inj := smoothTernaryFrame_injective hom T smooth
  let U := LinearMap.range T
  have rank : finrank k U = 3 := (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun k)
  have dim := U.finrank_quotient_add_finrank
  rw [rank,finrank_fin_fun] at dim
  let b := finBasisOfFinrankEq k (Vec k s ⧸ U) (show finrank k (Vec k s ⧸ U) = s-3 by omega)
  let q := b.equivFun.toLinearMap.comp U.mkQ
  let L (i : Fin (s-3)) := linForm (q.toMatrix' i)
  apply dimAtMost_of_affineDim_le
  apply singularCone_dimension_of_projection hom L (fun i ↦
    (homogeneousSubmodule (Fin s) k 1).sum_mem fun j _ ↦ (isHomogeneous_X k j).C_mul _)
  intro x hx van
  have zero : q x = 0 := by
    rw [← q.toMatrix'_mulVec x]
    funext i
    simpa [L,linForm,mulVec,dotProduct] using van i
  have inside : x ∈ U := (Submodule.Quotient.mk_eq_zero U).mp (b.equivFun.map_eq_zero_iff.mp zero)
  obtain ⟨u,rfl⟩ := inside
  rw [smooth u (singularPullback T hx),map_zero]

/-- A smooth ternary section defined over the algebraic closure suffices
for normality in a ground-field frame of the same rational subspace. -/
theorem normalInitial_of_smoothTernary {K : Type} [Field K] [CharZero K] {n s : ℕ}
    {F : Poly K n} (hom : F.IsHomogeneous 3) {U : Submodule K (Vec K n)} (rank : finrank K U = s)
    (T : Vec (Alg K) 3 →ₗ[Alg K] Vec (Alg K) n) (inside : LinearMap.range T ≤ baseSpace U)
    (smooth : ∀ u ∈ singularCone (linearPullback T (geometric F)), u = 0) : normalInitialSection F U s := by
  let b := finBasisOfFinrankEq K U rank
  let L := frameEmbedding b
  let J := (L.toMatrix'.map (algebraMap K (Alg K))).mulVecLin
  obtain ⟨inj,rangeJ⟩ := frameEmbedding_baseChange b
  obtain ⟨r,inv⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let E := r.comp T
  have lift (u) : J (E u) = T u := by
    obtain ⟨y,hy⟩ := rangeJ.ge (inside (LinearMap.mem_range_self T u))
    change J (r (T u)) = T u
    rw [← hy,show r (J y) = y from DFunLike.congr_fun inv y]
  have pull : linearPullback E (geometric (linearPullback L F)) = linearPullback T (geometric F) := by
    rw [show geometric (linearPullback L F) = linearPullback J (geometric F) from linearPullback_baseChange ..]
    exact MvPolynomial.funext fun u ↦ by simp only [eval_linearPullback,lift]
  have hg := homogeneous_linearPullback L hom
  obtain ⟨irr,dim⟩ := cubicNormal_of_smoothTernary (hg.map (algebraMap K (Alg K))) E (pull.symm ▸ smooth)
  refine ⟨L,frameEmbedding_injective b,?_,⟨hg,irr⟩,dim⟩
  exact (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr b.equivFun.symm.surjective)).trans
    (Submodule.range_subtype U)

/-- The polynomial may have geometric coefficients. Every original
normal where it does not vanish gives a smooth cubic plane section
inside its kernel. -/
theorem normalHyperplane_certificate (n : ℕ) (hn : 3 < n) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k n),
      F.IsHomogeneous 3 → F ≠ 0 → dimAtMost (singularCone F) (n-3:ℕ) →
      ∃ Q : Poly k n, Q ≠ 0 ∧ Q.totalDegree ≤ D ∧ ∀ a : Vec k n, eval a Q ≠ 0 →
        ∃ T : Vec k 3 →ₗ[k] Vec k n, LinearMap.range T ≤ LinearMap.ker (dotProductEquiv k _ a) ∧
          ∀ u ∈ singularCone (linearPullback T F), u = 0 := by
  obtain ⟨D,certificate⟩ := ternarySection_certificate n hn.le
  refine ⟨D,?_⟩
  intro k _ _ _ F hom nz small
  obtain ⟨P,np,deg,test⟩ := certificate k F hom nz small
  obtain ⟨v,hv⟩ := boundedPolynomialValue P np le_rfl
  let A (i : Fin 3) (j : Fin n) : k := (v (finProdFinEquiv (i,j))).val
  have hit : eval (ternaryFrameEntries A) P ≠ 0 := by
    have eq : ternaryFrameEntries A = fun i ↦ ((v i).val:k) := by
      funext i
      simp only [ternaryFrameEntries,A,Prod.mk.eta,Equiv.apply_symm_apply]
    rwa [eq]
  obtain ⟨j,b,fixed⟩ := projectionChart_of_frame (ternaryFrameMap A) hn
  have preserves (i) : tangentDirectionMap b j (A i) = A i := fixed _ ⟨Pi.single i 1,by
    funext l; simp [ternaryFrameMap,mulVec,dotProduct,Pi.single_apply,mul_ite]⟩
  let Q := projectedTernaryTest P j A
  have nb : eval b Q ≠ 0 := by rwa [show Q = _ from rfl,projectedTernaryTest_value,show _ = A from funext preserves]
  refine ⟨Q,fun z ↦ nb (z ▸ map_zero _),(projectedTernaryTest_degree P j A).trans deg,?_⟩
  intro a good
  let S i := tangentDirectionMap a j (A i)
  have smooth := test S ((projectedTernaryTest_value P j A a) ▸ good)
  rw [restricted_eq_linearPullback] at smooth
  refine ⟨ternaryFrameMap S,?_,smooth⟩
  rintro _ ⟨u,rfl⟩
  have zero (i) : S i ∈ LinearMap.ker (dotProductEquiv k _ a) :=
    (dotProduct_comm ..).trans (tangentDirection_orthogonal a j (A i))
  have sum : ternaryFrameMap S u = ∑ i, u i • S i := by
    funext l; simp [ternaryFrameMap,mulVec,dotProduct,Finset.sum_apply,mul_comm]
  rw [sum]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (zero i)

end DimensionGrowth
