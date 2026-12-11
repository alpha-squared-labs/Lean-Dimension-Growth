/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldGoodSection
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.HyperplanePolarDeterminant
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.CoordinateDimension
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.Algebra.MvPolynomial.Degrees

/-! A proper equation on the original five normal coordinates for
all bad hyperplanes of the threefold. Its degree is uniform in the
cubic and in the characteristic-zero field. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- The singular dimension and triple-point tests are independent of
the choice of four coordinates on the section. -/
theorem goodSurface_of_one_frame [IsAlgClosed k] [CharZero k] (F : Poly k n) (hom : F.IsHomogeneous 3)
    (J : Vec k 4 →ₗ[k] Vec k n) (inj : Function.Injective J)
    (small : dimAtMost (singularCone (linearPullback J F)) 1) (full : effective (linearPullback J F) = 4) :
    ¬badSurfaceSection F (LinearMap.range J) := by
  rintro ⟨L,li,eq,bad⟩
  have image : LinearMap.range L = LinearMap.range J := SetLike.coe_injective eq
  obtain ⟨r,rj⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  obtain ⟨s,sl⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr li)
  let q := r.comp L
  let p := s.comp J
  have jq (x) : J (q x) = L x := by
    obtain ⟨z,hz⟩ := (image ▸ LinearMap.mem_range_self L x : L x ∈ LinearMap.range J)
    change J (r (L x)) = L x
    rw [← hz,show r (J z) = z from DFunLike.congr_fun rj z]
  have lp (x) : L (p x) = J x := by
    obtain ⟨z,hz⟩ := (image.symm ▸ LinearMap.mem_range_self J x : J x ∈ LinearMap.range L)
    change L (s (J x)) = J x
    rw [← hz,show s (L z) = z from DFunLike.congr_fun sl z]
  have back (x) : p (q x) = x := by
    apply li
    rw [lp,jq]
  apply bad
  apply (cubicSurface_section_criteria (homogeneous_linearPullback L hom)).mp
  constructor
  · apply dimAtMost_of_affineDim_le
    refine (linearImage_dimension_le _ _ q p ?_ (fun x _ ↦ back x)).trans (affineDim_le_of_dimAtMost small)
    intro x h
    rw [singular_linearPullback_iff] at h ⊢
    rwa [jq,← image]
  · rintro ⟨v,nz,triple⟩
    apply (cubic_noTriple_iff_full_effective (homogeneous_linearPullback J hom)).mpr full
    refine ⟨q v,fun z ↦ nz ((back v).symm.trans (z ▸ map_zero p)),(sectionTriplePoint_iff_polar J hom _).mpr ?_⟩
    have zero := (sectionTriplePoint_iff_polar L hom v).mp triple
    apply MvPolynomial.funext
    intro y
    rw [eval_linearPullback,jq,← lp y,← eval_linearPullback,zero,map_zero,map_zero]

theorem projectionChart_of_frame {s : ℕ} (J : Vec k s →ₗ[k] Vec k n) (properRank : s < n) :
    ∃ (j : Fin n) (a : Vec k n), ∀ x ∈ LinearMap.range J, tangentDirectionMap a j x = x := by
  have dim := (LinearMap.finrank_range_le J).trans_eq (finrank_fin_fun k)
  have proper : LinearMap.range J ≠ ⊤ := by
    intro eq
    rw [eq,finrank_top,finrank_fin_fun] at dim
    omega
  obtain ⟨l,nl,van⟩ := (LinearMap.range J).exists_dual_map_eq_bot_of_lt_top proper.lt_top inferInstance
  let b := (dotProductEquiv k (Fin n)).symm l
  have nb : b ≠ 0 := (dotProductEquiv k _).symm.map_ne_zero_iff.mpr nl
  obtain ⟨j,nj⟩ : ∃ j, b j ≠ 0 := by by_contra! z; exact nb (funext z)
  let a := (b j)⁻¹ • b
  refine ⟨j,a,?_⟩
  intro x hx
  have lx : l x = 0 := (Submodule.map_le_iff_le_comap.mp van.le) hx
  have bx : b ⬝ᵥ x = 0 := by
    change dotProductEquiv k _ b x = 0
    rwa [show dotProductEquiv k _ b = l from (dotProductEquiv k _).apply_symm_apply l]
  have ax : dot x a = 0 := by
    change x ⬝ᵥ ((b j)⁻¹ • b) = 0
    rw [dotProduct_smul,dotProduct_comm x b,bx,smul_zero]
  rw [tangentDirectionMap_apply,ax,zero_smul,sub_zero,show a j = 1 from inv_mul_cancel₀ nj,one_smul]

def projectedTernaryTest (P : Poly k (3*n)) (j : Fin n) (A : Fin 3 → Vec k n) : Poly k n :=
  aeval (ternaryFrameEntries (fun i ↦ hyperplaneProjectedCoords j (A i))) P

theorem projectedTernaryTest_value (P : Poly k (3*n)) (j : Fin n) (A : Fin 3 → Vec k n) (a : Vec k n) :
    eval a (projectedTernaryTest P j A) = eval (ternaryFrameEntries (fun i ↦ tangentDirectionMap a j (A i))) P := by
  change aeval (R := k) a (aeval _ P) = _
  rw [comp_aeval_apply]
  simp only [MvPolynomial.aeval_eq_eval,ternaryFrameEntries,hyperplaneProjectedCoords_value]
  rfl

theorem projectedTernaryTest_degree (P : Poly k (3*n)) (j : Fin n) (A : Fin 3 → Vec k n) :
    (projectedTernaryTest P j A).totalDegree ≤ P.totalDegree := by
  apply (totalDegree_aeval_le (f := ternaryFrameEntries (fun i ↦ hyperplaneProjectedCoords j (A i)))
    (D := 1) P ?_).trans_eq (mul_one _)
  intro i _
  exact hyperplaneProjectedCoords_degree j (A (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

private theorem ternaryFrameMap_sum (A : Fin 3 → Vec k n) (y : Vec k 3) :
    ternaryFrameMap A y = ∑ i, y i • A i := by
  funext j
  simp [ternaryFrameMap,mulVec,dotProduct,Finset.sum_apply,mul_comm]

private theorem projectedFrame_boundary [Infinite k] (F : Poly k n) (A : Fin 3 → Vec k n)
    (w a : Vec k n) (j : Fin n) :
    linearPullback (cubicInfinity k) (linearPullback ((tangentDirectionMap a j).comp
      (extendTernaryFrame (ternaryFrameMap A) w)) F) =
        restricted F (fun i ↦ tangentDirectionMap a j (A i)) := by
  rw [restricted_eq_linearPullback]
  apply MvPolynomial.funext
  intro x
  simp [eval_linearPullback,LinearMap.comp_apply,extendTernaryFrame_apply,cubicInfinity,ternaryFrameMap_sum]

/-- A uniform degree bound on an equation vanishing at every original
normal of a bad hyperplane. The equation may have geometric coefficients. -/
theorem threefold_badHyperplane_certificate :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k 5),
      F.IsHomogeneous 3 → Irreducible F → 4 ≤ effective F → dimAtMost (singularCone F) 2 →
      ∃ Q : Poly k 5, Q ≠ 0 ∧ Q.totalDegree ≤ D ∧ ∀ a : Vec k 5, a ≠ 0 →
        badSurfaceSection F (LinearMap.ker (dotProductEquiv k _ a)) → eval a Q = 0 := by
  obtain ⟨D,certificate⟩ := ternarySection_certificate 5 (by decide)
  refine ⟨D+12,?_⟩
  intro k _ _ _ F hom irr rank sing
  obtain ⟨P,np,degree,test⟩ := certificate k F hom irr.ne_zero sing
  obtain ⟨A,w,hit,full⟩ := extend_smoothTernaryTest F hom rank P np test
  let J := extendTernaryFrame (ternaryFrameMap A) w
  have inj := fullRank_cubicFrame_injective J F full
  obtain ⟨j,b,fixed⟩ := projectionChart_of_frame J (by decide)
  have cols (i) : A i ∈ LinearMap.range J := by
    refine ⟨cubicInfinity k (Pi.single i 1),?_⟩
    simp [J,extendTernaryFrame_apply,cubicInfinity,ternaryFrameMap_sum,Pi.single_apply,ite_smul]
  have base : (tangentDirectionMap b j).comp J = J := LinearMap.ext fun z ↦ fixed (J z) (LinearMap.mem_range_self J z)
  obtain ⟨x,minor⟩ := (cubic_polarRank_test _ (homogeneous_linearPullback J hom)).mp full
  let M := projectedPolarMatrix j J x F
  let R := projectedTernaryTest P j A
  have nz : eval b (R*M.det) ≠ 0 := by
    rw [map_mul,show R = _ from rfl,projectedTernaryTest_value,show M = _ from rfl,projectedPolarMatrix_det,base]
    simpa only [funext fun i ↦ fixed (A i) (cols i)] using mul_ne_zero hit minor
  have dR : R.totalDegree ≤ D := (projectedTernaryTest_degree P j A).trans degree
  refine ⟨R*M.det,fun z ↦ nz (z ▸ map_zero _),(totalDegree_mul ..).trans (Nat.add_le_add dR
    (projectedPolarMatrix_degree j J x hom)),?_⟩
  intro a na bad
  by_contra nonzero
  rw [map_mul] at nonzero
  let L := (tangentDirectionMap a j).comp J
  have fullL : effective (linearPullback L F) = 4 := (cubic_polarRank_test _ (homogeneous_linearPullback L hom)).mpr
    ⟨x,fun zero ↦ (right_ne_zero_of_mul nonzero) ((projectedPolarMatrix_det j J x F a).trans zero)⟩
  have smooth := test _ ((projectedTernaryTest_value P j A a) ▸ left_ne_zero_of_mul nonzero)
  rw [← projectedFrame_boundary F A w a j] at smooth
  obtain ⟨_,small⟩ := cubicSurface_of_smoothBoundary (homogeneous_linearPullback L hom) smooth
  let f := dotProductEquiv k _ a
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero ((dotProductEquiv k _).map_ne_zero_iff.mpr na)
  rw [finrank_fin_fun] at dim
  have injL := fullRank_cubicFrame_injective L F fullL
  have image : LinearMap.range L = LinearMap.ker f := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ((LinearMap.finrank_range_of_inj injL).trans
      ((finrank_fin_fun k).trans (show 4 = finrank k (LinearMap.ker f) by dsimp [f]; omega)))
    rintro y ⟨z,rfl⟩
    change a ⬝ᵥ tangentDirectionMap a j (J z) = 0
    exact (dotProduct_comm ..).trans (tangentDirection_orthogonal a j (J z))
  exact (goodSurface_of_one_frame F hom L injL small fullL) (image.symm ▸ bad)

end DimensionGrowth
