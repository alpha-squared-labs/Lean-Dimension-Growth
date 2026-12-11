/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.FourMovingShear
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoMovingBlocks
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixPencilResidualBlock

/-! The full tangential splitting of the moving rank-four case. The
residual binary pencil is regular and has no zero projective member. -/

public noncomputable section
open Module Matrix Submodule
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] {m : ℕ}

@[expose] def restrictedMember {s : ℕ} (P : Pencil k m) (X : Vec k s →ₗ[k] Vec k m) (t : Vec k 2) :
    Mat k s := X.toMatrix'ᵀ*(P.matrix t)*X.toMatrix'

theorem restrictedMember_pair {s : ℕ} (P : Pencil k m) (X : Vec k s →ₗ[k] Vec k m) (t : Vec k 2) (x y : Vec k s) :
    x ⬝ᵥ (P.restrictedMember X t) *ᵥ y=X x ⬝ᵥ (P.matrix t) *ᵥ X y := by
  rw [restrictedMember,←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,X.toMatrix'_mulVec,X.toMatrix'_mulVec]

private theorem quad_shear (M : Mat k m) (sym : M.IsSymm) (u z : Vec k m) (c : k) :
    quad M (u+c • z)=quad M u+c*(2*(z ⬝ᵥ M *ᵥ u))+c^2*quad M z := by
  change (u+c • z) ⬝ᵥ M *ᵥ (u+c • z)=u ⬝ᵥ M *ᵥ u+c*(2*(z ⬝ᵥ M *ᵥ u))+c^2*(z ⬝ᵥ M *ᵥ z)
  simp only [mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    sym.dotProduct_mulVec_comm (x:=u) (y:=z)]
  ring

structure FourFrame (P : Pencil k 6) where
  L : Vec k 2 →ₗ[k] Vec k 6
  X : Vec k 2 →ₗ[k] Vec k 6
  v : Vec k 6
  z : Vec k 6
  common : v∈P.commonRadical
  nonzero : v≠0
  cover : ∀ y : Vec k 6,∃ (a : Vec k 2) (b : k) (u : Vec k 2) (c : k),y=L a+b • v+X u+c • z
  form : ∀ (a : Vec k 2) (b : k) (u : Vec k 2) (c : k) (t : Vec k 2),
    quad (P.matrix t) (L a+b • v+X u+c • z)=quad (P.matrix t) (X u)+c*(a ⬝ᵥ t)
  regular : ∃ p,(P.restrictedMember X p).det≠0
  members : ∀ t,t≠0 → P.restrictedMember X t≠0

private theorem zeroRestrictedMember (P : Pencil k 6) (W A : Submodule k (Vec k 6))
    (inside : W≤coordinateAnnihilator A) (image : ∀ t : Vec k 2,t≠0 → W.map (P.matrix t).mulVecLin=A)
    (X : Vec k 2 →ₗ[k] Vec k 6) (total : X.range ⊔ W=coordinateAnnihilator A)
    (t : Vec k 2) (zero : P.restrictedMember X t=0) :
    restrictedMatrixRadical (P.matrix t) (coordinateAnnihilator A)=coordinateAnnihilator A := by
  let D := coordinateAnnihilator A
  have dx (u) : X u∈D := (show X.range≤coordinateAnnihilator A from total ▸ le_sup_left) (X.mem_range_self u)
  apply le_antisymm inf_le_left
  intro y hy
  apply (mem_restrictedMatrixRadical _ _ _).mpr ⟨hy,?_⟩
  intro z hz
  obtain ⟨_,⟨u,rfl⟩,w,hw,rfl⟩ := Submodule.mem_sup.mp (total.symm ▸ hy)
  obtain ⟨_,⟨u',rfl⟩,w',hw',rfl⟩ := Submodule.mem_sup.mp (total.symm ▸ hz)
  have sym : (P.matrix t).IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  change (X u'+w') ⬝ᵥ (P.matrix t) *ᵥ (X u+w)=0
  rw [mulVec_add,dotProduct_add,P.crossImage_orthogonal W A image t _ _ (D.add_mem (dx _) (inside hw')) hw,
    add_zero,add_dotProduct,sym.dotProduct_mulVec_comm (x:=w'),P.crossImage_orthogonal W A image t _ _ (dx _) hw',add_zero,
    ←P.restrictedMember_pair,zero,zero_mulVec,dotProduct_zero]

theorem fourFrame_of_crossSpaces [NeZero (2:k)] (P : Pencil k 6) (minimum : P.minRank 3)
    (p : Vec k 2) (peak : 4≤(P.matrix p).rank) (W A : Submodule k (Vec k 6))
    (dW : finrank k W=3) (crossN : finrank k A=1) (inside : W≤coordinateAnnihilator A)
    (image : ∀ t : Vec k 2,t≠0 → W.map (P.matrix t).mulVecLin=A)
    (v : Vec k 6) (hv : v∈P.commonRadical) (nv : v≠0) (vw : v∈W) :
    Nonempty P.FourFrame := by
  let D := coordinateAnnihilator A
  have dD : finrank k D=5 := by
    have := coordinateAnnihilator_rank A
    dsimp only [D]
    omega
  have split (t : Vec k 2) (nt : t≠0) := orthogonalRestriction (P.matrix t)
    ((P.sym₀.smul _).add (P.sym₁.smul _)) (image t nt) inside
  have np : p≠0 := by rintro rfl; simp [matrix] at peak
  have atP : restrictedMatrixRadical (P.matrix p) D=W := by
    have inc : W≤restrictedMatrixRadical (P.matrix p) D := (split p np).1 ▸ le_sup_left
    have dim := (split p np).2
    change finrank k D-finrank k (restrictedMatrixRadical (P.matrix p) D)+2*finrank k A=(P.matrix p).rank at dim
    exact (Submodule.eq_of_le_of_finrank_le inc (by omega)).symm
  obtain ⟨z₀,out₀⟩ : ∃ z : Vec k 6,z∉D := by
    by_contra! h
    have top : D=⊤ := top_unique (fun x _ ↦ h x)
    rw [top,finrank_top,finrank_fin_fun] at dD
    omega
  obtain ⟨L,pair₀,inW,spanW⟩ := P.threeSpace_crossFrame_of_vector W A image z₀ out₀ dW v hv nv vw
  obtain ⟨X₀,inj₀,dis₀,total₀⟩ := complementFrame W D inside (s:=2) (by omega)
  obtain ⟨z,X,out,inj,dis,total,pair,iso,orth⟩ := P.shear_crossAndResidual W A image inside z₀ out₀ L inW pair₀ X₀ inj₀ dis₀ total₀
  have full : D ⊔ k ∙ z=⊤ := Submodule.eq_of_le_of_finrank_eq le_top
    ((Submodule.finrank_sup_span_singleton out).trans (by rw [dD,finrank_top,finrank_fin_fun]))
  have dx (u) : X u∈D := (show X.range≤coordinateAnnihilator A from total ▸ le_sup_left) (X.mem_range_self u)
  have cv : ∀ t : Vec k 2,v∈(P.matrix t).mulVecLin.ker := by simpa only [commonRadical,Submodule.mem_iInf] using hv
  refine ⟨⟨L,X,v,z,hv,nv,?_,?_,?_,?_⟩⟩
  · intro y
    obtain ⟨y',hh,y'',line,rfl⟩ := Submodule.mem_sup.mp (show y∈D ⊔ k ∙ z from full ▸ trivial)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp line
    change y'∈coordinateAnnihilator A at hh
    obtain ⟨_,⟨u,rfl⟩,w,hw,rfl⟩ := Submodule.mem_sup.mp (total.symm ▸ hh)
    obtain ⟨a,b,rfl⟩ := spanW w hw
    exact ⟨a,b,u,c,by abel⟩
  · intro a b u c t
    let M := P.matrix t
    have sym : M.IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
    let g := L a+b • v
    have wg : g∈W := W.add_mem (inW _) (W.smul_mem _ vw)
    have q : quad M (g+X u)=quad M (X u) := by
      change (g+X u) ⬝ᵥ M *ᵥ (g+X u)=_
      rw [mulVec_add,dotProduct_add,P.crossImage_orthogonal W A image t _ _ (D.add_mem (inside wg) (dx _)) wg,
        zero_add,add_dotProduct,sym.dotProduct_mulVec_comm (x:=g),P.crossImage_orthogonal W A image t _ _ (dx _) wg,zero_add]
      rfl
    change quad M (g+X u+c • z)=_
    rw [quad_shear M sym,q,show quad M z=0 from iso t,mul_zero,add_zero]
    have comp : z ⬝ᵥ M *ᵥ (g+X u)=z ⬝ᵥ M *ᵥ L a := by
      simp only [g,mulVec_add,mulVec_smul,show M *ᵥ v=0 from cv t,smul_zero,add_zero,dotProduct_add,
        show z ⬝ᵥ M *ᵥ X u=0 from orth u t,add_zero]
    rw [comp,pair]
  · refine ⟨p,?_⟩
    have same : X.toMatrix'.mulVecLin=X := LinearMap.mulVecLin_toMatrix' X
    exact residualComplement_det _ ((P.sym₀.smul _).add (P.sym₁.smul _)) D W atP X.toMatrix'
      (same.symm ▸ inj) (same.symm ▸ total) (same.symm ▸ dis)
  · intro t ht vanish
    have dim := (split t ht).2
    rw [P.zeroRestrictedMember W A inside image X total t vanish,Nat.sub_self] at dim
    have rank := minimum t ht
    omega

theorem fourFrame_exists [CharZero k] (P : Pencil k 6) (minimum : P.minRank 3) (block : P.movingBlock 4 1 1 2) :
    Nonempty P.FourFrame := by
  obtain ⟨_,_,p,A,maximal,rank,common,crossN,s,inside,_,all⟩ := block
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp common.ge)
  have dims := coordinateAnnihilator_rank A
  have small := Submodule.finrank_mono inside
  have every : ∀ t : Vec k 2,v∈(P.matrix t).mulVecLin.ker := by simpa only [commonRadical,Submodule.mem_iInf] using hv
  exact P.fourFrame_of_crossSpaces minimum p rank.ge P.maximalRadicalSpan A (by omega) crossN inside
    (fun t ht ↦ (all t ht).1) v hv nv (P.kernel_le_maximalRadicalSpan p maximal (every p))

end DimensionGrowth.Pencil
