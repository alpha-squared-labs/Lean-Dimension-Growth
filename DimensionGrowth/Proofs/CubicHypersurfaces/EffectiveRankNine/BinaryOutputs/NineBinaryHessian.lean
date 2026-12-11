/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineTransverseKernel
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHessianPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankFourHessianCentres

/-! A rank-nine Hessian for the nonsingular single binary output in
the quadric-span count in effective rank nine. The two blocks arise in a pencil of Hessians of the
original cubic, also when it has a nonzero vertex. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [NeZero (2:k)] {n R : ℕ} {F : Poly k n}

/-- For an active single binary output the radical on H is exactly S,
of codimension two. -/
theorem binaryTangent_restriction (hom : F.IsHomogeneous 3) {S H : Submodule k (Vec k n)}
    (sh : S≤H) (s : S)
    (L : H →ₗ[k] Vec k 2) (f : S →ₗ[k] k) (Q : Mat k 2) (onto : Function.Surjective L)
    (sym : Q.IsSymm) (det : Q.det≠0) (kernel : ∀ x : H, L x=0 ↔ x.val∈S) (fs : f s≠0)
    (outputs : ∀ (v : S) (x : H), eval x.val (polar F v.val)=f v*quad Q (L x)) :
    restrictedMatrixRadical (hessian F s.val) H=S ∧ finrank k S+2=finrank k H := by
  let M := hessian F s.val
  have pair := binaryOutput_polarPair hom L f Q sym outputs s
  have rad : restrictedMatrixRadical M H=S := by
    ext x
    rw [mem_restrictedMatrixRadical]
    constructor
    · rintro ⟨xh,orth⟩
      let v : H := ⟨x,xh⟩
      apply (kernel v).mp
      apply Matrix.eq_zero_of_mulVec_eq_zero det
      apply dotProduct_eq_zero
      intro z
      obtain ⟨w,rfl⟩ := onto z
      have vanish := (pair w v).symm.trans (orth w.val w.property)
      exact (dotProduct_comm ..).trans ((mul_eq_zero.mp vanish).resolve_left (mul_ne_zero (NeZero.ne (2:k)) fs))
    · intro xs
      let v : H := ⟨x,sh xs⟩
      refine ⟨v.property,fun w hw ↦ ?_⟩
      have eq := pair ⟨w,hw⟩ v
      rw [(kernel v).mpr xs,mulVec_zero,dotProduct_zero,mul_zero] at eq
      exact eq
  have ker : L.ker.map H.subtype=S := by
    ext x
    exact ⟨fun ⟨y,hy,e⟩ ↦ e ▸ (kernel y).mp hy,fun xs ↦ ⟨⟨x,sh xs⟩,(kernel _).mpr xs,rfl⟩⟩
  have size := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,←Submodule.finrank_map_subtype_eq,ker] at size
  exact ⟨rad,by omega⟩

private theorem binaryTangent_rank (hom : F.IsHomogeneous 3) {S H : Submodule k (Vec k n)}
    (sh : S≤H) (s : S) (nonzero : hessian F s.val *ᵥ s.val≠0)
    (L : H →ₗ[k] Vec k 2) (f : S →ₗ[k] k) (Q : Mat k 2) (onto : Function.Surjective L)
    (sym : Q.IsSymm) (det : Q.det≠0) (kernel : ∀ x : H, L x=0 ↔ x.val∈S) (fs : f s≠0)
    (outputs : ∀ (v : S) (x : H), eval x.val (polar F v.val)=f v*quad Q (L x)) :
    4≤(hessian F s.val).rank := by
  let M := hessian F s.val
  obtain ⟨rad,size⟩ := binaryTangent_restriction hom sh s L f Q onto sym det kernel fs outputs
  have image : k ∙ (M *ᵥ s.val) ≤ S.map M.mulVecLin :=
    (Submodule.span_singleton_le_iff_mem ..).mpr (Submodule.mem_map_of_mem s.property)
  have one := Submodule.finrank_mono image
  rw [finrank_span_singleton nonzero] at one
  have bound := restrictedMatrix_rank_lower M (hessian_isSymm F s.val) H
  dsimp only at bound
  rw [show restrictedMatrixRadical M H=S from rad] at bound
  change 4≤M.rank
  omega

/-- At positive transverse rank R a single nonsingular binary output
forces generic Hessian rank at least R+3. The centre is obtained in
the field of the flags itself, with no assumption on the vertex. -/
theorem oneBinaryOutput_hessianRank_atLeast [Infinite k] (hom : F.IsHomogeneous 3) {A E S H : Submodule k (Vec k n)}
    (flag : normalFlag F A S H R) (pos : 0<R) (binary : oneBinaryOutput F E S H) :
    ∃ x, R+3≤(hessian F x).rank := by
  obtain ⟨_,sh,_,L,f,Q,onto,active,sym,det,kernel,_,outputs⟩ := binary
  obtain ⟨s,p,W,fs,nonzero,_,dead,dim⟩ := normalFlag_activeTangentPencil hom flag pos f active
  have four := binaryTangent_rank hom sh s nonzero L f Q onto sym det kernel fs outputs
  obtain ⟨t,_,rank⟩ := symmetricPencil_rankGain (hessian F s.val) (hessian F p) (hessian_isSymm F s.val) W dead
  refine ⟨s.val+t • p,?_⟩
  have eq : hessian F (s.val+t • p)=hessian F s.val+t • hessian F p := by
    simp only [←cubicHessianMap_apply hom,map_add,map_smul]
  rw [eq]
  omega

/-- The R=6 branch in the quadric-span count in effective rank nine has an original rank-nine Hessian,
including the inverse image of the geometric nine-variable model. -/
theorem nineVariable_rankSixHessian [Infinite k] (hom : F.IsHomogeneous 3) {A E S H : Submodule k (Vec k n)}
    (flag : normalFlag F A S H 6) (binary : oneBinaryOutput F E S H) :
    ∃ x, 9≤(hessian F x).rank :=
  oneBinaryOutput_hessianRank_atLeast hom flag (by decide) binary

end DimensionGrowth
