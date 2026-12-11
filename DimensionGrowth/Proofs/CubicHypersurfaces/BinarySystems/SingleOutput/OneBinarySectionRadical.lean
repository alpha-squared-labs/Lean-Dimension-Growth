/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.OneBinarySectionHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankFourHessianCentres
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests

/-! The restricted Hessian on the original marked hyperplane has the
section vertex as its exact radical at a suitable point of that hyperplane. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] {n : ℕ}

theorem restrictedGram_rankBound {m : ℕ} (M : Mat k n) (H : Submodule k (Vec k n))
    (v : Fin m → H) :
    finrank k (restrictedMatrixRadical M H)+(Matrix.of fun i j ↦ (v i).val ⬝ᵥ M *ᵥ (v j).val).rank≤finrank k H := by
  let b := finBasis k H
  let B : Matrix (Fin n) (Fin (finrank k H)) k := Matrix.of fun i j ↦ (b j).val i
  have cols : B.col=H.subtype ∘ b := rfl
  have inj : Function.Injective B.mulVecLin := Matrix.mulVec_injective_iff.mpr
    (cols ▸ b.linearIndependent.map' H.subtype H.ker_subtype)
  have range : B.mulVecLin.range=H := by
    rw [B.range_mulVecLin,cols,Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_top,H.range_subtype]
  have gram := flagFrame_gramRank B M inj
  rw [range] at gram
  have coord (i) : (v i).val∈B.mulVecLin.range := range.symm ▸ (v i).property
  choose w hw using coord
  let P : Matrix (Fin (finrank k H)) (Fin m) k := Matrix.of fun i j ↦ w j i
  let Q := Matrix.of fun i j ↦ (v i).val ⬝ᵥ M *ᵥ (v j).val
  have col (i) : (B*P).col i=(v i).val := hw i
  have eq : Pᵀ*(Bᵀ*M*B)*P=Q := by
    rw [show Pᵀ*(Bᵀ*M*B)*P=(B*P)ᵀ*(M*(B*P)) by simp [transpose_mul,Matrix.mul_assoc]]
    ext i j
    change (B*P).col i ⬝ᵥ M *ᵥ (B*P).col j=_
    rw [col,col]
    rfl
  have cap := (rank_mul_le_left (Pᵀ*(Bᵀ*M*B)) P).trans (rank_mul_le_right Pᵀ (Bᵀ*M*B))
  rw [eq] at cap
  exact (Nat.add_le_add_left cap _).trans_eq gram

theorem oneBinaryOutput_vertexPair_zero [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {E S H : Submodule k (Vec k n)} (binary : oneBinaryOutput F E S H)
    {a : Vec k n} (ha : a∈E) {u v : Vec k n} (hu : u∈H) (hv : v∈H) :
    u ⬝ᵥ hessian F a *ᵥ v=0 := by
  obtain ⟨es,_,_,L,f,Q,_,_,sym,_,_,ker,output⟩ := binary
  let a' : S := ⟨a,es ha⟩
  have atA := binaryOutput_polarPair hom L f Q sym output a' ⟨u,hu⟩ ⟨v,hv⟩
  rwa [(ker a').mpr ha,mul_zero,zero_mul] at atA

theorem oneBinaryOutput_sectionRadical_of_triple [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {E S H : Submodule k (Vec k n)} (binary : oneBinaryOutput F E S H) (dim : finrank k E+3=finrank k H)
    (h : H) (v : Fin 3 → H) (det : (Matrix.of fun i j ↦ (v i).val ⬝ᵥ hessian F h.val *ᵥ (v j).val).det≠0) :
    restrictedMatrixRadical (hessian F h.val) H=E := by
  have bound := restrictedGram_rankBound (hessian F h.val) H v
  rw [rank_of_det_ne_zero det,Fintype.card_fin] at bound
  apply Eq.symm (Submodule.eq_of_le_of_finrank_le ?_ (by omega))
  intro a ha
  apply (mem_restrictedMatrixRadical _ _ _).mpr ⟨binary.2.1 (binary.1 ha),?_⟩
  intro z hz
  change z ⬝ᵥ hessian F h.val *ᵥ a=0
  rw [cubicHessian_mul_swap hom]
  exact oneBinaryOutput_vertexPair_zero hom binary ha hz h.property

theorem oneBinaryOutput_sectionRadical [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {E S H : Submodule k (Vec k n)} (binary : oneBinaryOutput F E S H) (dim : finrank k E+3=finrank k H) :
    ∃ h∈H,restrictedMatrixRadical (hessian F h) H=E := by
  obtain ⟨h,v,det⟩ := oneBinaryOutput_sectionHessianTriple hom binary
  exact ⟨h.val,h.property,oneBinaryOutput_sectionRadical_of_triple hom binary dim h v det⟩

end DimensionGrowth
