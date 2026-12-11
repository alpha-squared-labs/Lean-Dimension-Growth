/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTenPolarSupport

/-! A common isotropic point at which the differentials of a polar net
span one line gives a two-pencil cover of all its low-rank members. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private def polarValueMap {k : Type} [Field k] {n : ℕ} (W : Submodule k (Poly k n))
    (x : Vec k n) : W →ₗ[k] Vec k n where
  toFun q := (quadricHessian k n q.val) *ᵥ x
  map_add' a b := by change (quadricHessian k n (a.val+b.val)) *ᵥ x=_;rw [map_add,Matrix.add_mulVec]
  map_smul' t a := by change (quadricHessian k n (t • a.val)) *ᵥ x=_;rw [map_smul,Matrix.smul_mulVec];rfl

private theorem mapInfRank {k : Type} [Field k] {n : ℕ} (f : Vec k n →ₗ[k] Vec k n) (H : Submodule k (Vec k n)) :
    finrank k (H.map f)+finrank k ↥(H ⊓ f.ker)=finrank k H := by
  have h := (f.domRestrict H).finrank_range_add_finrank_ker
  rwa [LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype,
    LinearMap.range_domRestrict] at h

/-- In a three-dimensional net with a member of rank at least three, a
common isotropic point with a nonzero one-dimensional differential makes
the rank-at-most-two locus lie in two ground-field pencils. -/
theorem rankOneBasePoint_lowPolarPencils {k : Type} [Field k] [Infinite k] {n : ℕ}
    (W : Submodule k (Poly k n)) (dim : finrank k W=3) (hom : ∀ q∈W,q.IsHomogeneous 2)
    (regular : ∃ p : W,3≤effective p.val) (x l : Vec k n) (nl : l≠0) (iso : l ⬝ᵥ x=0)
    (line : ∀ q : W,(quadricHessian k n q.val) *ᵥ x∈k ∙ l) (live : ∃ q : W,(quadricHessian k n q.val) *ᵥ x≠0) :
    lowPolarPencilCover W := by
  classical
  let : Module.Finite k W := Module.finite_of_finrank_pos (by omega)
  let H := (dotProductEquiv k _ l).ker
  have hdim : finrank k H+1=n := by
    simpa only [finrank_fin_fun] using (dotProductEquiv k (Fin n) l).finrank_ker_add_one_of_ne_zero
      (fun eq ↦ nl ((dotProductEquiv k (Fin n)).map_eq_zero_iff.mp eq))
  let Z := (polarValueMap W x).ker
  let T : Submodule k W := ⨅ h : H,(k ∙ l).comap (polarValueMap W h.val)
  have test (q : W) : q∈T ↔ H.map (quadricHessian k n q.val).mulVecLin≤k ∙ l := by
    constructor
    · intro ht y hy
      obtain ⟨h,hh,rfl⟩ := hy
      exact ((Submodule.mem_iInf _).mp ht (⟨h,hh⟩:H))
    · intro incl;apply (Submodule.mem_iInf _).mpr
      intro h;exact incl ⟨h.val,h.property,rfl⟩
  have properZ : Z≠⊤ := by
    obtain ⟨q,live⟩ := live
    exact fun top ↦ live (show q∈Z from top ▸ Submodule.mem_top)
  have properT : T≠⊤ := by
    obtain ⟨p,large⟩ := regular
    intro top
    let A := quadricHessian k n p.val
    have im := Submodule.finrank_mono ((test p).mp (top ▸ Submodule.mem_top))
    rw [finrank_span_singleton nl] at im
    have ambient := A.mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun,quadricHessian_rank_effective (hom _ p.property)] at ambient
    have restr := mapInfRank A.mulVecLin H
    have inter := Submodule.finrank_mono (inf_le_right : H ⊓ A.mulVecLin.ker≤_)
    change finrank k (H.map A.mulVecLin)≤1 at im
    exact (show ∀ {d n r k i j : ℕ},d+1=n → r+k=n → j+i=d → i≤k → j≤1 → 3≤r → False by
      intros;omega) hdim ambient restr inter im large
  have small (U : Submodule k W) (proper : U≠⊤) : finrank k U≤2 := by
    have ht := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
    rw [finrank_top,dim] at ht;omega
  refine ⟨{Z,T},(Finset.card_insert_le ..).trans (by simp),?_,?_⟩
  · intro U member
    rcases Finset.mem_insert.mp member with rfl | mem
    · exact small Z properZ
    exact (Finset.mem_singleton.mp mem).symm ▸ small T properT
  intro q low
  by_cases zero : q∈Z
  · exact ⟨Z,Finset.mem_insert_self ..,zero⟩
  refine ⟨T,Finset.mem_insert_of_mem (Finset.mem_singleton_self _),(test q).mpr ?_⟩
  let A := quadricHessian k n q.val
  obtain ⟨a,repr⟩ := Submodule.mem_span_singleton.mp (line q)
  change a • l=A *ᵥ x at repr
  have na : a≠0 := fun eq ↦ zero (by change A *ᵥ x=0;rw [←repr,eq,zero_smul])
  have ker : A.mulVecLin.ker≤H := by
    intro y hy
    have sym := (quadricHessian_spec (hom _ q.property)).1.dotProduct_mulVec_comm (x:=y) (y:=x)
    change y ⬝ᵥ A *ᵥ x=x ⬝ᵥ A *ᵥ y at sym
    change A *ᵥ y=0 at hy
    rw [←repr,hy,dotProduct_zero,dotProduct_smul,smul_eq_mul] at sym
    change l ⬝ᵥ y=0
    rw [dotProduct_comm];exact (mul_eq_zero.mp sym).resolve_left na
  have ambient := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun,quadricHessian_rank_effective (hom _ q.property)] at ambient
  have restr := mapInfRank A.mulVecLin H
  rw [inf_of_le_right ker] at restr
  have lineIn : k ∙ l≤H.map A.mulVecLin := by
    apply (Submodule.span_singleton_le_iff_mem ..).mpr
    have value : a • l∈H.map A.mulVecLin := repr ▸ ⟨x,iso,rfl⟩
    exact (H.map A.mulVecLin).smul_mem_iff na |>.mp value
  have equal := Submodule.eq_of_le_of_finrank_le lineIn (by
    rw [finrank_span_singleton nl]
    exact (show ∀ {d n r k j : ℕ},d+1=n → r+k=n → j+k=d → r≤2 → j≤1 by intros;omega) hdim ambient restr low)
  exact equal.ge

end DimensionGrowth
