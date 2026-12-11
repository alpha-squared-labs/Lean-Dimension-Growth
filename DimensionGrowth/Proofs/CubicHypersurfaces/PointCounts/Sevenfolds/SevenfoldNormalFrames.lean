/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.NormalFrameProjection
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.AbnormalTwoNormalFrames
import Mathlib.LinearAlgebra.Matrix.Dual

/-! The first two or three normals of a sevenfold. In the six coordinates
transverse to a fixed smooth ternary section, three successive shifts
of a nonzero coefficient vector are independent. This gives a common
codimension-three bound for the two exceptional frame loci. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

private def shiftedRow (i : Fin 3) : Vec k 3 →ₗ[k] Vec k 6 :=
  let p (j : Fin 3) := LinearMap.proj (R := k) (φ := fun _ : Fin 3 ↦ k) j
  LinearMap.pi (![![p 0,p 1,p 2,0,0,0],![0,p 0,p 1,p 2,0,0],![0,0,p 0,p 1,p 2,0]] i)

private theorem shiftedRow_independent {t : Vec k 3} (nz : t ≠ 0) :
    LinearIndependent k (fun i ↦ shiftedRow i t) := by
  let M := Matrix.of (fun i ↦ shiftedRow i t)
  have fromMinor (c : Fin 3 → Fin 6) (nc : (M.submatrix id c).det ≠ 0) :
      LinearIndependent k (fun i ↦ shiftedRow i t) :=
    LinearIndependent.of_comp (LinearMap.funLeft k k c) (Matrix.linearIndependent_rows_of_det_ne_zero nc)
  by_cases first : t 0 ≠ 0
  · apply fromMinor ![0,1,2]
    simpa [M,Matrix.det_fin_three,shiftedRow] using pow_ne_zero 3 first
  by_cases second : t 1 ≠ 0
  · apply fromMinor ![1,2,3]
    simpa [M,Matrix.det_fin_three,shiftedRow,not_ne_iff.mp first] using pow_ne_zero 3 second
  have third : t 2 ≠ 0 := fun h ↦ nz (funext (fun i ↦ by
    fin_cases i <;> first | exact not_ne_iff.mp first | exact not_ne_iff.mp second | exact h))
  apply fromMinor ![2,3,4]
  simpa [M,Matrix.det_fin_three,shiftedRow,not_ne_iff.mp first,not_ne_iff.mp second] using pow_ne_zero 3 third

private theorem transverseNormalPencil (r : ℕ) (hr : 0 < r) (cap : r ≤ 3)
    (q : Vec k 9 →ₗ[k] Vec k 6) (onto : Function.Surjective q) :
    ∃ L : Vec k 3 →ₗ[k] Vec k (r*9), Function.Injective L ∧
      (∀ t ≠ 0, LinearIndependent k (normalFrameMatrix (L t)).row) ∧
      ∀ t, q.ker ≤ (normalFrameMatrix (L t)).mulVecLin.ker := by
  let f := (dotProductEquiv k (Fin 9)).symm.toLinearMap.comp
    (q.dualMap.comp (dotProductEquiv k (Fin 6)).toLinearMap)
  have inf : Function.Injective f := (dotProductEquiv k (Fin 9)).symm.injective.comp
    ((LinearMap.dualMap_injective_of_surjective onto).comp (dotProductEquiv k (Fin 6)).injective)
  let p (j : Fin 9) := LinearMap.proj (R := k) (φ := fun _ : Fin 9 ↦ k) j
  let L : Vec k 3 →ₗ[k] Vec k (r*9) := LinearMap.pi fun j ↦
    let a : Fin r × Fin 9 := finProdFinEquiv.symm j
    (p a.2).comp (f.comp (shiftedRow (Fin.castLE cap a.1)))
  have row (t : Vec k 3) (i : Fin r) :
      (normalFrameMatrix (L t)).row i = f (shiftedRow (Fin.castLE cap i) t) := by
    funext j
    change (p (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2)
      (f (shiftedRow (Fin.castLE cap (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1) t)) = _
    rw [Equiv.symm_apply_apply]; rfl
  have independent (t) (nt : t ≠ 0) : LinearIndependent k (normalFrameMatrix (L t)).row := by
    rw [funext (row t)]
    exact ((shiftedRow_independent nt).comp (Fin.castLE cap) (Fin.castLE_injective cap)).map' f
      (LinearMap.ker_eq_bot.mpr inf)
  refine ⟨L,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_),independent,?_⟩
  · intro t ht
    by_contra nt
    exact (independent t nt).ne_zero ⟨0,hr⟩ (by rw [ht]; rfl)
  · intro t v hv
    change normalFrameMatrix (L t) *ᵥ v = 0
    funext i
    change (dotProductEquiv k (Fin 9) ((normalFrameMatrix (L t)).row i)) v = 0
    rw [row]
    simp only [f,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply,
      LinearMap.dualMap_apply,LinearMap.comp_apply,LinearMap.mem_ker.mp hv,map_zero]

/-- Both parent ranks satisfy this geometric bound, with the complexity
chosen before the field and the cubic. Full rank outside the cover yields
a smooth ternary section of the common kernel. -/
theorem sevenfold_normalFrameCover (r : ℕ) (hr : 0 < r) (cap : r ≤ 3) :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (F : Poly k 9),
      F.IsHomogeneous 3 → F ≠ 0 → dimAtMost (singularCone F) 6 →
      ∃ Z : Set (Vec k (r*9)), complexity Z b ∧ dimAtMost Z (r*9-3:ℕ) ∧
        ∀ z ∉ Z, ∃ T : Vec k 3 →ₗ[k] Vec k 9,
          LinearMap.range T ≤ (normalFrameMatrix z).mulVecLin.ker ∧
          ∀ u ∈ singularCone (linearPullback T F), u = 0 := by
  classical
  obtain ⟨D,certificate⟩ := ternarySection_certificate 9 (by decide)
  let h := Fintype.card (Fin r → Fin 9)
  let b := max h (r+r*D)
  refine ⟨r*9+b+1,?_⟩
  intro k _ _ _ F hom nz sing
  obtain ⟨P,np,deg,test⟩ := certificate k F hom nz sing
  obtain ⟨v,hv⟩ := boundedPolynomialValue P np le_rfl
  let A (i : Fin 3) (j : Fin 9) : k := (v (finProdFinEquiv (i,j))).val
  have hit : eval (ternaryFrameEntries A) P ≠ 0 := by
    have eq : ternaryFrameEntries A = fun i ↦ ((v i).val:k) := by
      funext i; simp [ternaryFrameEntries,A]
    rwa [eq]
  have smooth := test A hit
  rw [restricted_eq_linearPullback] at smooth
  let U := LinearMap.range (ternaryFrameMap A)
  have size : finrank k U = 3 := (LinearMap.finrank_range_of_inj (smoothTernaryFrame_injective hom _ smooth)).trans
    (finrank_fin_fun k)
  have qr := U.finrank_quotient_add_finrank
  rw [size,finrank_fin_fun] at qr
  have quotientRank : finrank k (Vec k 9 ⧸ U) = 6 := Nat.add_right_cancel (show finrank k (Vec k 9 ⧸ U)+3 = 6+3 from qr)
  let B := finBasisOfFinrankEq k (Vec k 9 ⧸ U) quotientRank
  let q := B.equivFun.toLinearMap.comp U.mkQ
  have onto : Function.Surjective q := B.equivFun.surjective.comp (LinearMap.range_eq_top.mp U.range_mkQ)
  obtain ⟨L,inj,rank,ann⟩ := transverseNormalPencil r hr cap q onto
  let idx := Fintype.equivFin (Fin r → Fin 9)
  let E (j : Fin h) (l : Fin r) : Vec k 9 := Pi.single (idx.symm j l) 1
  let Q (j : Fin h) := normalFrameTernaryTest P A (E j)
  have homog (i) : (Q i).IsHomogeneous (r+r*P.totalDegree) := normalFrameTernaryTest_homogeneous ..
  let Z := {z : Vec k (r*9) | ∀ j, eval z (Q j) = 0}
  have inKer (i) : A i ∈ q.ker := by
    have mem : A i ∈ U := ⟨Pi.single i 1,by
      funext l; simp [ternaryFrameMap,mulVec,dotProduct,Pi.single_apply,mul_ite]⟩
    change B.equivFun (U.mkQ (A i)) = 0
    exact B.equivFun.map_eq_zero_iff.mpr ((Submodule.Quotient.mk_eq_zero U).mpr mem)
  refine ⟨Z,?_,homogeneousEquations_dimension Q homog L inj ?_,?_⟩
  · let chart : Chart k (r*9) := ⟨List.ofFn Q,[]⟩
    have eq : Z = chart.carrier := by
      ext z
      simp only [Z,chart,Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_ofFn_iff,List.not_mem_nil,
        false_implies,implies_true,and_true]
    rw [eq]
    apply Chart.complexity_carrier
    refine ⟨by simp [chart,b],?_⟩
    intro f hf
    obtain ⟨i,rfl⟩ : ∃ i, Q i = f := List.mem_ofFn.mp (by simpa only [chart,List.append_nil] using hf)
    exact (homog i).totalDegree_le.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left r deg) r).trans (le_max_right ..))
  · intro t nt
    obtain ⟨c,good⟩ := normalFrameTernaryTest_detects P A hit (L t) (rank t nt) (fun i ↦ ann t (inKer i))
    exact ⟨idx c,by simpa only [Q,E,Equiv.symm_apply_apply] using good⟩
  · intro z out
    obtain ⟨j,nj⟩ : ∃ j, eval z (Q j) ≠ 0 := by simpa [Z] using out
    exact normalFrameTernaryTest_smooth F P test A (E j) z nj

end DimensionGrowth
