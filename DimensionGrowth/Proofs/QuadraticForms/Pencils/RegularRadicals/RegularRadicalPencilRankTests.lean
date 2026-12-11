/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularSpecializationFrame
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantFrameTests
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilCommonRadical

/-! The two generators of a binary pencil give one rectangular matrix
whose kernel is its common radical. Finite coefficient tests preserve
its rank and the ranks realized at nonzero geometric directions. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.RegularRadical
open SixRegular
variable {R k : Type} [CommRing R] [Field k] {n N : ℕ}

def stacked (A B : Mat R N) : Matrix (Fin (N+N)) (Fin N) R := Fin.append A B

theorem stacked_map {S : Type} [CommRing S] (A B : Mat R N) (φ : R →+* S) :
    (stacked A B).map φ=stacked (A.map φ) (B.map φ) := by
  ext i j
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · exact (congrArg (fun w : Vec R N ↦ φ (w j)) (Fin.append_left A B a)).trans (congrFun (Fin.append_left (A.map φ) (B.map φ) a).symm j)
  · exact (congrArg (fun w : Vec R N ↦ φ (w j)) (Fin.append_right A B b)).trans (congrFun (Fin.append_right (A.map φ) (B.map φ) b).symm j)

theorem commonRadical_eq_ker (P : Pencil k N) :
    P.commonRadical=(stacked P.M₀ P.M₁).mulVecLin.ker := by
  ext x
  simp only [Pencil.commonRadical,Submodule.mem_iInf,LinearMap.mem_ker,Matrix.mulVecLin_apply]
  constructor
  · intro all
    have a := all (Pi.single 0 1)
    have b := all (Pi.single 1 1)
    simp [Pencil.matrix] at a b
    funext i
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · simpa only [stacked,mulVec,Pi.zero_apply,Fin.append_left P.M₀ P.M₁ i] using congrFun a i
    · simpa only [stacked,mulVec,Pi.zero_apply,Fin.append_right P.M₀ P.M₁ i] using congrFun b i
  · intro zero t
    have a : P.M₀ *ᵥ x=0 := funext fun i ↦ by simpa only [stacked,mulVec,Pi.zero_apply,Fin.append_left P.M₀ P.M₁ i] using congrFun zero (i.castAdd N)
    have b : P.M₁ *ᵥ x=0 := funext fun i ↦ by simpa only [stacked,mulVec,Pi.zero_apply,Fin.append_right P.M₀ P.M₁ i] using congrFun zero (i.natAdd N)
    simp [Pencil.matrix,add_mulVec,smul_mulVec,a,b]

theorem stacked_rank_add_radical (P : Pencil k N) :
    (stacked P.M₀ P.M₁).rank+finrank k P.commonRadical=N := by
  rw [commonRadical_eq_ker,←finrank_range_mulVecLin]
  exact (stacked P.M₀ P.M₁).mulVecLin.finrank_range_add_finrank_ker.trans (finrank_fin_fun _)

/-- A member with the rank of the stacked matrix has precisely the common kernel. -/
theorem kernel_of_peak (P : Pencil k N) (t : Vec k 2)
    (peak : (P.matrix t).rank=(stacked P.M₀ P.M₁).rank) :
    (P.matrix t).mulVecLin.ker=P.commonRadical := by
  have h := (P.matrix t).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun,peak] at h
  have dims := stacked_rank_add_radical P
  exact (Submodule.eq_of_le_of_finrank_le (show P.commonRadical≤(P.matrix t).mulVecLin.ker from iInf_le _ t)
    (Nat.add_left_cancel (h.trans dims.symm)).le).symm

/-- A single finite set compares all ranks attained at nonzero binary
directions in the two geometric fibres and the rank of the stacked matrix. -/
theorem frameRankTests (U : Frame R n N) (m : ℕ) :
    ∃ H : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ a∈H,φ a=0 ↔ ψ a=0) →
      ((stacked ((U.change φ).member 0) ((U.change φ).member 1)).rank=m ↔
        (stacked ((U.change ψ).member 0) ((U.change ψ).member 1)).rank=m) ∧
      ∀ r : ℕ, (∃ t : Vec k 2,t≠0 ∧ ((U.change φ).matrixAt t).rank=r) ↔
        ∃ s : Vec l 2,s≠0 ∧ ((U.change ψ).matrixAt s).rank=r := by
  let A := stacked (U.member 0) (U.member 1)
  let M : Mat (Poly R 2) N := fun i j ↦ X 0*C (U.member 0 i j)+X 1*C (U.member 1 i j)
  obtain ⟨V,stackRank⟩ := determinantFrame_rankTests A m
  choose T ranks using fun r : Fin (N+1) ↦ determinantFrame_rankTests M r.val
  let S := (Finset.univ.biUnion T) ∪ (Finset.univ.image (X (R:=R) : Fin 2 → Poly R 2))
  obtain ⟨H,matchDir⟩ := polynomialFrame_specialization S
  refine ⟨V∪H,?_⟩
  intro k l _ _ _ _ φ ψ same
  have evalMat {E : Type} [Field E] (ρ : R →+* E) (t : Vec E 2) :
      M.map (eval₂Hom ρ t)=(U.change ρ).matrixAt t := by
    ext i j
    change eval₂Hom ρ t (X 0*C (U.member 0 i j)+X 1*C (U.member 1 i j))=_
    simp [Frame.matrixAt,Frame.change,Frame.member]
  have stack := stackRank k l φ ψ (fun a ha ↦ same a (Finset.mem_union_left _ ha))
  change (A.map φ).rank=m ↔ (A.map ψ).rank=m at stack
  rw [show A=stacked (U.member 0) (U.member 1) from rfl,stacked_map,stacked_map] at stack
  refine ⟨stack,?_⟩
  have transport {E L : Type} [Field E] [IsAlgClosed E] [Field L] [IsAlgClosed L]
      (α : R →+* E) (β : R →+* L) (equal : ∀ a∈H,α a=0 ↔ β a=0)
      (t : Vec E 2) (nt : t≠0) : ∃ s : Vec L 2,s≠0 ∧ ((U.change β).matrixAt s).rank=((U.change α).matrixAt t).rank := by
    obtain ⟨s,atPoint⟩ := matchDir E L α β equal t
    have bound := ((U.change α).matrixAt t).rank_le_card_height
    let r : Fin (N+1) := ⟨_,by simpa only [Fintype.card_fin,Nat.lt_succ_iff] using bound⟩
    have comparison := ranks r E L (eval₂Hom α t) (eval₂Hom β s) (fun f hf ↦
      atPoint f (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,hf⟩)))
    rw [evalMat,evalMat] at comparison
    refine ⟨s,?_,comparison.mp rfl⟩
    intro zero
    apply nt
    funext i
    have p := atPoint (X i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    simpa [zero] using p.mpr (by simp [zero])
  intro r
  constructor
  · rintro ⟨t,nt,rfl⟩
    exact transport φ ψ (fun a ha ↦ same a (Finset.mem_union_right _ ha)) t nt
  · rintro ⟨t,nt,rfl⟩
    exact transport ψ φ (fun a ha ↦ (same a (Finset.mem_union_right _ ha)).symm) t nt

end DimensionGrowth.RegularRadical
