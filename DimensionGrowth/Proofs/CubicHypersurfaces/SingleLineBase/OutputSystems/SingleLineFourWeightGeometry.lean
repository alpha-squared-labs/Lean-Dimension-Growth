/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavyHessian
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.RepeatedBoundaryDimension
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicMonomialWeights
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveDoubleLine
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Full Hessian and singular codimension constrain the light rows in the
eight-variable arithmetic quotient of a four-output system. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- Without this weight inequality the first coordinate hyperplane would
cut out a pure cube, forcing singular codimension at most two. -/
theorem eightWeight_noCube {K : Type} [Field K] [CharZero K] {G : Poly K 8} {w : Vec ℝ 8}
    (geo : geoForm 3 G) (cod : singularCodim G 3) (weights : normalWeights G w) :
    2*w (Tuple.sort w 1)+w (Tuple.sort w 2)≤1 := by
  classical
  let σ := Tuple.sort w
  let u := w ∘ σ
  let P := geometric G
  let k := Alg K
  have cubic : P.IsHomogeneous 3 := geo.1.map _
  have price : normalWeights P w := ⟨weights.1,fun a ha ↦ weights.2 a (by
    simpa only [P,geometric,support_map_of_injective _ (algebraMap K (Alg K)).injective] using ha)⟩
  have sorted : Monotone u := Tuple.monotone_sort w
  have back (j : Fin 8) : u (σ.symm j)=w j := congrArg w (σ.apply_symm_apply j)
  have first (i : Fin 8) (ne : i≠σ 0) : u 1≤w i := (sorted (Fin.pos_iff_ne_zero.mpr
    (fun eq ↦ ne ((σ.apply_symm_apply i).symm.trans (congrArg σ eq))))).trans_eq (back i)
  have second (i : Fin 8) (h₀ : i≠σ 0) (h₁ : i≠σ 1) : u 2≤w i := by
    have not0 : σ.symm i≠0 := fun h ↦ h₀ ((σ.apply_symm_apply i).symm.trans (congrArg σ h))
    have not1 : σ.symm i≠1 := fun h ↦ h₁ ((σ.apply_symm_apply i).symm.trans (congrArg σ h))
    have le : (2:Fin 8)≤σ.symm i := by omega
    exact (sorted le).trans_eq (back i)
  change 2*u 1+u 2≤1
  by_contra! high
  let e : Vec k 8 := Pi.single (σ 1) 1
  let c := eval e P
  let H := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 8 ↦ k) (σ 0)).ker
  have ne0 : (LinearMap.proj (R:=k) (φ:=fun _ : Fin 8 ↦ k) (σ 0))≠0 := fun z ↦ by
    have ev := LinearMap.congr_fun z (Pi.single (σ 0) 1)
    simp at ev
  have dim : finrank k H+1=8 := by simpa only [finrank_fin_fun] using Dual.finrank_ker_add_one_of_ne_zero ne0
  have shape : geometricDoublePlaneSection G := by
    refine ⟨H,LinearMap.proj (σ 1),c • LinearMap.proj (σ 1),dim,?_⟩
    intro x hx
    have at0 : x (σ 0)=0 := hx
    let y := (x (σ 1)) • e
    have agree : eval x P=eval y P := by
      conv_lhs => rw [P.as_sum]
      conv_rhs => rw [P.as_sum]
      simp only [map_sum]
      apply Finset.sum_congr rfl
      intro a ha
      have deg : a.degree=3 := by rw [Finsupp.degree_eq_weight_one]; exact cubic (mem_support_iff.mp ha)
      obtain ⟨i,j,l,eq⟩ := cubic_exponent_triple deg
      have mon : monomial a (P.coeff a)=C (P.coeff a)*X i*X j*X l := by
        simp only [X,C_mul_monomial,monomial_mul_monomial,mul_one,eq]
      rw [mon]; simp only [map_mul,eval_C,eval_X]
      have axis0 : y (σ 0)=0 := by simp [y,e]
      by_cases ni : i=σ 0
      · rw [ni,at0,axis0]; ring
      by_cases nj : j=σ 0
      · rw [nj,at0,axis0]; ring
      by_cases nl : l=σ 0
      · rw [nl,at0,axis0]; ring
      have cost := price.2 a ha
      have single (h : Fin 8) : (∑ j,((Finsupp.single h 1 : Fin 8 →₀ ℕ) j:ℝ)*w j)=w h := by simp [Finsupp.single_apply]
      rw [eq] at cost
      simp only [Finsupp.add_apply,Nat.cast_add,add_mul,Finset.sum_add_distrib,single] at cost
      have ii : i=σ 1 := by by_contra h; linarith [second i ni h,first j nj,first l nl]
      have jj : j=σ 1 := by by_contra h; linarith [second j nj h,first i ni,first l nl]
      have ll : l=σ 1 := by by_contra h; linarith [second l nl h,first i ni,first j nj]
      simp [ii,jj,ll,y,e]
    change eval x P=(x (σ 1))^2*(c*x (σ 1))
    rw [agree,cubic.eval_smul]; dsimp only [c]; ring
  rcases geometricDoublePlaneSection_codimension geo shape with ⟨r,hr,dr⟩|⟨r,hr,dr⟩ <;>
    obtain ⟨s,hs,ds⟩ := cod <;> have eq : r=s := by exact_mod_cast hr.symm.trans hs
  all_goals omega

private theorem matchedRows (n : ℕ) (σ τ : Equiv.Perm (Fin n)) (a b : Fin n) (room : a.val+b.val<n) :
    ∃ j, a≤σ.symm (τ j) ∧ b≤σ.symm j := by
  let j (i : Fin (n-b.val)) := σ ⟨b.val+i.val,by omega⟩
  have jin : Function.Injective j := by
    intro i l eq
    have h := congrArg (fun x : Fin n ↦ (σ.symm x).val) eq
    apply Fin.ext
    simpa [j] using h
  by_contra! small
  have bound (i) : (σ.symm (τ (j i))).val<a.val := by
    apply lt_of_not_ge
    intro le
    have bad := small (j i) le
    simp [j,Fin.lt_def] at bad
  let m (i : Fin (n-b.val)) : Fin a.val := ⟨(σ.symm (τ (j i))).val,bound i⟩
  have inject : Function.Injective m := by
    intro i l eq
    apply jin; apply τ.injective; apply σ.symm.injective
    exact Fin.ext (congrArg (fun z : Fin a.val ↦ z.val) eq)
  have size := Fintype.card_le_of_injective m inject
  simp only [Fintype.card_fin] at size
  omega

/-- For a full Hessian its determinant matches four heavy columns to
distinct rows. Each sorted pair with index sum at most seven fits the entry budget. -/
theorem eightWeight_fullHessian_matching {k : Type} [Field k] {G : Poly k 8} {w : Vec ℝ 8}
    (hom : G.IsHomogeneous 3) (weights : normalWeights G w) (x : Vec k 8)
    (full : 8≤(hessian G x).rank) :
    (∑ i,w i)+4*w (Tuple.sort w 0)≤4 ∧ ∀ (a b : Fin 8), a.val+b.val<8 →
      w (Tuple.sort w 0)+w (Tuple.sort w a)+w (Tuple.sort w b)≤1 := by
  classical
  let σ := Tuple.sort w
  let u := w ∘ σ
  have sorted : Monotone u := Tuple.monotone_sort w
  have back (j : Fin 8) : u (σ.symm j)=w j := congrArg w (σ.apply_symm_apply j)
  let H := hessian G x
  have onto : Function.Surjective H.mulVec := Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    (le_antisymm H.rank_le_card_height (by simpa only [Fintype.card_fin] using full))
  have det := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det H).mp (Matrix.mulVec_surjective_iff_isUnit.mp onto))
  rw [det_apply] at det
  obtain ⟨τ,_,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero det
  have product : (∏ i,H (τ i) i)≠0 := fun zero ↦ nz (by simp [zero])
  let e (i : Fin 8) : Vec k 8 := Pi.single i 1
  have axis (j : Fin 8) : supportedAtWeight w (w j) (e j) := by
    intro i nz
    by_contra! lt
    exact nz (Pi.single_eq_of_ne (show i≠j from fun eq ↦ lt_irrefl _ (eq ▸ lt)) _)
  have hit (i : Fin 8) : u 0+w (τ i)+w i≤1 := by
    apply cubicMixedPolar_weight weights (show supportedAtWeight w (u 0) x from
      fun j _ ↦ (sorted (Fin.zero_le (σ.symm j))).trans_eq (back j)) (axis (τ i)) (axis i)
    rw [cubicMixedPolar_hessian hom]
    simpa only [H,e,single_one_dotProduct,mulVec_single_one,Matrix.col_apply] using
      Finset.prod_ne_zero_iff.mp product i (Finset.mem_univ _)
  have total := Finset.sum_le_sum fun i (_ : i∈Finset.univ) ↦ hit i
  simp only [Finset.sum_add_distrib,Equiv.sum_comp τ w,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at total
  norm_num at total
  refine ⟨by change (∑ i,w i)+4*u 0≤4; linarith only [total],?_⟩
  intro a b room
  obtain ⟨i,row,col⟩ := matchedRows 8 σ τ a b room
  change u 0+u a+u b≤1
  linarith only [hit i,(sorted row).trans_eq (back _),(sorted col).trans_eq (back _)]

/-- An expensive six-side rectangular quotient forces the four light rows
to fit the original singular-space height budget. -/
theorem eightWeight_fourLightRows {K : Type} [Field K] [CharZero K] {G : Poly K 8} {w : Vec ℝ 8}
    (geo : geoForm 3 G) (cod : singularCodim G 3) (weights : normalWeights G w)
    (full : ∃ x : Vec (Alg K) 8, 8≤(hessian (geometric G) x).rank)
    (expensive : 50/19 < ∑ i : Fin 6,w (Tuple.sort w (Fin.natAdd 2 i))) :
    (∑ i : Fin 4,w (Tuple.sort w (i.castAdd 4)))≤25/19 := by
  let σ := Tuple.sort w
  let u := w ∘ σ
  obtain ⟨x,rank⟩ := full
  have geometricWeights : normalWeights (geometric G) w := ⟨weights.1,fun a ha ↦ weights.2 a (by
    simpa only [geometric,support_map_of_injective _ (algebraMap K (Alg K)).injective] using ha)⟩
  obtain ⟨total,matching⟩ := eightWeight_fullHessian_matching (geo.1.map _) geometricWeights x rank
  have cube := eightWeight_noCube geo cod weights
  have sorted : Monotone u := Tuple.monotone_sort w
  have all : (∑ i,w i)=u 0+u 1+u 2+u 3+u 4+u 5+u 6+u 7 := by
    rw [←Equiv.sum_comp σ w];simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add];rfl
  rw [all] at total
  change _+4*u 0≤4 at total
  have middle : u 0+u 3+u 4≤1 := matching 3 4 (by decide)
  change 2*u 1+u 2≤1 at cube
  simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add] at expensive ⊢
  change 50/19<u 2+u 3+u 4+u 5+u 6+u 7 at expensive
  change u 0+u 1+u 2+u 3≤25/19
  linarith only [total,middle,cube,expensive,sorted (by decide : (2:Fin 8)≤3),sorted (by decide : (3:Fin 8)≤4)]

end DimensionGrowth
