/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryPencilResultant
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinarySectionDiscriminant
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces

/-! A binary pencil with nonzero resultant determines the entire
reduced singular span and the actual vertex of its cubic section. -/

public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n R : ℕ}

private theorem diagonalPolar {F : Poly k n} (hom : F.IsHomogeneous 3) (s x : Vec k n) :
    x ⬝ᵥ hessian F s *ᵥ x=2*eval x (polar F s) := by
  rw [←cubicHessianMap_apply hom]
  exact (quadricHessian_spec (cubicPolar_homogeneous hom s)).2.2 x

/-- A nonzero resultant also guarantees that the two quadrics
are linearly independent in their three coefficient coordinates. -/
theorem binaryPencilResultant_injective (Q : Matrix (Fin 3) (Fin 2) k) (nq : binaryPencilResultant Q≠0) :
    Function.Injective Q.mulVec := by
  obtain ⟨i,j,det⟩ : ∃ i j, binaryOutputPairMinor Q i j≠0 := by
    by_contra! zero
    exact nq (by simp [binaryPencilResultant,zero])
  intro x y eq
  apply Matrix.mulVec_injective_of_det_ne_zero (M:=Q.submatrix ![i,j] id) det
  exact funext (fun h ↦ congrFun eq (![i,j] h))

/-- A singular point would give a common zero of the two binary
polars at its image in H/S. The resultant forces that image to vanish. -/
theorem coprimeBinaryOutput_intrinsicSpan_field {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A E S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R) (output : coprimeBinaryOutput F E S H) :
    (S : Set (Vec k n))={x | x ∈ H ∧ ∀ w ∈ H, eval x (polar F w)=0} := by
  obtain ⟨_,sh,_,L,u,Q,_,onto,nq,kerL,_,values⟩ := output
  ext x
  constructor
  · exact fun xs ↦ ⟨sh xs,fun w hw ↦ normalFlag_sectionTangents flag xs hw⟩
  rintro ⟨xh,sing⟩
  let x' : H := ⟨x,xh⟩
  apply (kerL x').mp
  by_contra nonzero
  apply nq (binaryPencilResultant_of_commonZero Q (L x') nonzero ?_)
  intro i
  obtain ⟨s,eq⟩ := onto (Pi.single i 1)
  have e := values s x' x'
  rw [eq,mulVec_single_one,diagonalPolar hom,sing s.val (sh s.property),mul_zero] at e
  exact e.symm

/-- A singular point would give a common zero of the two binary
polars at its image in H/S. The resultant forces that image to vanish. -/
theorem coprimeBinaryOutput_intrinsicSpan [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A E S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R) (output : coprimeBinaryOutput F E S H) :
    (S : Set (Vec k n))={x | x ∈ H ∧ ∀ w ∈ H, eval x (polar F w)=0} :=
  coprimeBinaryOutput_intrinsicSpan_field hom flag output

/-- The common kernel of the two outputs is the vertex of the
entire section; it has codimension two in the singular span. -/
theorem coprimeBinaryOutput_sectionVertex_of_odd [Infinite k] [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A E S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R) (output : coprimeBinaryOutput F E S H) :
    sectionVertexSpace F H=E ∧ finrank k E+2=finrank k S := by
  have span := coprimeBinaryOutput_intrinsicSpan_field hom flag output
  obtain ⟨es,sh,_,L,u,Q,surL,surU,nq,_,ku,values⟩ := output
  have eS : sectionVertexSpace F H≤S := fun x hx ↦ (Set.ext_iff.mp span x).mpr
    ⟨hx.1,fun w hw ↦ sectionVertex_tangentVanishing_of_odd hom hx hw⟩
  have ker : u.ker.map S.subtype=E := by
    ext x
    exact ⟨fun ⟨s,hs,eq⟩ ↦ eq ▸ (ku s).mp hs,fun xs ↦ ⟨⟨x,es xs⟩,(ku _).mpr xs,rfl⟩⟩
  refine ⟨le_antisymm ?_ ?_,?_⟩
  · intro s hs
    let s' : S := ⟨s,eS hs⟩
    apply (ku s').mp
    apply binaryPencilResultant_injective Q nq
    rw [mulVec_zero]
    have van (x y : Vec k 2) : x ⬝ᵥ binarySymmetricEntries (Q *ᵥ u s') *ᵥ y=0 := by
      obtain ⟨w,rfl⟩ := surL x
      obtain ⟨z,rfl⟩ := surL y
      rw [←values,cubicHessian_mul_swap hom s'.val z.val,hessian_doublePolar]
      exact polar_vanishes_on_subspace (F:=polar F s) (U:=H) hs.2 w.property z.val z.property
    have entry (i j : Fin 2) : binarySymmetricEntries (Q *ᵥ u s') i j=0 := by
      simpa [mulVec_single_one,Matrix.col_apply] using van (Pi.single i 1) (Pi.single j 1)
    ext i
    fin_cases i
    · exact entry 0 0
    · exact entry 0 1
    · exact entry 1 1
  · intro s hs
    let v : S := ⟨s,es hs⟩
    refine ⟨sh (es hs),?_⟩
    intro x hx
    have eq := values v ⟨x,hx⟩ ⟨x,hx⟩
    rw [diagonalPolar hom,(ku v).mpr hs,mulVec_zero] at eq
    have m : binarySymmetricEntries (0 : Vec k 3)=0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    exact (mul_eq_zero.mp (eq.trans (by rw [m,zero_mulVec,dotProduct_zero]))).resolve_left (NeZero.ne (2:k))
  · rw [←ker,Submodule.finrank_map_subtype_eq]
    have dim := u.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surU,finrank_top,finrank_fin_fun] at dim
    omega

/-- The common kernel of the two outputs is the vertex of the
entire section; it has codimension two in the singular span. -/
theorem coprimeBinaryOutput_sectionVertex [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A E S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R) (output : coprimeBinaryOutput F E S H) :
    sectionVertexSpace F H=E ∧ finrank k E+2=finrank k S :=
  coprimeBinaryOutput_sectionVertex_of_odd hom flag output

end DimensionGrowth
