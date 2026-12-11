/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.SortedWeightRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.CommonTransverseRadicals
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavyHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TernaryPolarPencil
import Mathlib.Algebra.MvPolynomial.Funext

/-! The hyperplane of the lightest coordinate and the kernel of the first
three rows. On that kernel a single transverse derivative describes the
entire gradient. The two highest axes belong to its radical. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem eightWeight_threeRowFlag {k : Type} [Field k] [CharZero k] {G : Poly k 8} {w : Vec ℝ 8}
    (hom : G.IsHomogeneous 3) (weights : normalWeights G w)
    (tangent : 1<w (Tuple.sort w 1)+2*w (Tuple.sort w 3))
    (high : 1<w (Tuple.sort w 0)+w (Tuple.sort w 3)+w (Tuple.sort w 6)) :
    let S := (sortedRows (LinearMap.id : Vec k 8 →ₗ[k] Vec k 8) w 3 (by decide)).ker
    let H := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 8 ↦ k) (Tuple.sort w 0)).ker
    ∃ (A : Submodule k (Vec k 8)) (r : ℕ), normalFlag G A S H r ∧ r≤3 := by
  classical
  intro S H
  let I : Vec k 8 →ₗ[k] Vec k 8 := LinearMap.id
  let σ := Tuple.sort w
  let u := w ∘ σ
  let e : Vec k 8 := Pi.single (σ 0) 1
  let T := (sortedRows I w 6 (by decide)).ker
  let M := hessian G e
  let Q := (2:k)⁻¹ • M
  let A := restrictedMatrixRadical Q S
  have ord : Monotone u := Tuple.monotone_sort w
  have support {m : ℕ} (hm : m<8) (v : Vec k 8) (hv : v∈(sortedRows I w m hm).ker) :
      supportedAtWeight w (w (σ ⟨m,hm⟩)) v :=
    sortedWeight_support w v _ fun j hj ↦ congrFun (show sortedRows I w m hm v=0 from hv) ⟨j.val,hj⟩
  have supportS (v : Vec k 8) (hv : v∈S) : supportedAtWeight w (u 3) v := support (m:=3) (by decide) v hv
  have supportT (v : Vec k 8) (hv : v∈T) : supportedAtWeight w (u 6) v := support (m:=6) (by decide) v hv
  have axis (i : Fin 8) : supportedAtWeight w (w i) (Pi.single i (1:k)) := by
    intro j nz
    by_contra! bad
    exact nz (Pi.single_eq_of_ne (show j≠i from fun eq ↦ lt_irrefl _ (eq ▸ bad)) _)
  have incl : T≤S := by
    intro v hv
    change sortedRows I w 3 (by decide) v=0
    funext i
    exact congrFun (show sortedRows I w 6 (by decide) v=0 from hv) ⟨i.val,i.isLt.trans (by decide : 3<6)⟩
  have rad : T≤A := by
    intro v hv
    refine (mem_restrictedMatrixRadical Q S v).mpr ⟨incl hv,fun z hz ↦ ?_⟩
    have dead : cubicMixedPolar G e z v=0 := by
      by_contra nz
      have cap := cubicMixedPolar_weight weights (axis (σ 0)) (supportS z hz) (supportT v hv) nz
      exact (not_le_of_gt high) cap
    rw [cubicMixedPolar_hessian hom] at dead
    change z ⬝ᵥ ((2:k)⁻¹ • hessian G e) *ᵥ v=0
    rw [smul_mulVec,dotProduct_smul,dead,smul_zero]
  have dimension (m : ℕ) (hm : m<8) : finrank k (sortedRows I w m hm).ker+m=8 := by
    let Z := sortedRows I w m hm
    have onto := sortedRows_surjective I w m hm Function.surjective_id
    have size := Z.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at size
    change finrank k Z.ker+m=8
    omega
  have ds : finrank k S=5 := by have h := dimension 3 (by decide);change finrank k S+3=8 at h;omega
  have dt : finrank k T=2 := by have h := dimension 6 (by decide);change finrank k T+6=8 at h;omega
  have smaller : A≤S := inf_le_left
  have upper := Submodule.finrank_mono smaller
  have lower := Submodule.finrank_mono rad
  have pn : (LinearMap.proj (R:=k) (φ:=fun _ : Fin 8 ↦ k) (σ 0))≠0 := by
    intro zero
    have h := LinearMap.congr_fun zero e
    simp [e] at h
  have ne : e≠0 := fun zero ↦ one_ne_zero (show (1:k)=0 by simpa [e] using congrFun zero (σ 0))
  have pair (x : Vec k 8) : quad Q x=eval x (pderiv (σ 0) G) := by
    have val := (quadricHessian_spec (cubicPolar_homogeneous hom e)).2.2 x
    change quad (cubicHessianMap G e) x=2*eval x (polar G e) at val
    rw [cubicHessianMap_apply hom,eval_polar_eq_dot_gradient] at val
    change x ⬝ᵥ ((2:k)⁻¹ • hessian G e) *ᵥ x=_
    rw [smul_mulVec,dotProduct_smul,smul_eq_mul,show x ⬝ᵥ (hessian G e) *ᵥ x=2*eval x (pderiv (σ 0) G) by
      change x ⬝ᵥ (hessian G e) *ᵥ x=2*(e ⬝ᵥ gradientAt G x) at val
      simpa only [e,single_one_dotProduct,gradientAt] using val]
    ring
  refine ⟨A,finrank k S-finrank k A,⟨smaller,fun x hx ↦ congrFun (show sortedRows I w 3 (by decide) x=0 from hx) 0,
    by simpa only [finrank_fin_fun] using Dual.finrank_ker_add_one_of_ne_zero pn,e,Q,ne,(hessian_isSymm G e).smul _,?_,?_,
    Set.ext (mem_restrictedMatrixRadical Q S),by omega⟩,by omega⟩
  · ext x; change x (σ 0)=0 ↔ e ⬝ᵥ x=0
    rw [show e ⬝ᵥ x=x (σ 0) from single_one_dotProduct ..]
  · intro x hx j
    by_cases eq : j=σ 0
    · subst j; simp [e,pair]
    have pos : (1:Fin 8) ≤ σ.symm j := Fin.pos_iff_ne_zero.mpr (fun hit ↦ eq ((σ.apply_symm_apply j).symm.trans (congrArg σ hit)))
    have le : u 1≤w j := (ord pos).trans_eq (congrArg w (σ.apply_symm_apply j))
    have van := weightedPolar_vanish hom weights (axis j) (supportS x hx)
      (show 1<w j+2*u 3 by change 1<u 1+2*u 3 at tangent;linarith only [le,tangent])
    simpa only [e,Pi.single_eq_of_ne eq,mul_zero,single_one_dotProduct,gradientAt] using van

end DimensionGrowth
