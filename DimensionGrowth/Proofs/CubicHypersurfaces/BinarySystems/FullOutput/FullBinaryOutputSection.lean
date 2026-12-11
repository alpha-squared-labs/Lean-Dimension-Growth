/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputDeterminant
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinarySectionDiscriminant
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces

/-! The singular span and vertex of a section with all binary quadrics
as outputs are intrinsic. -/

public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n R : ℕ}

private theorem diagonalPolar {F : Poly k n} (hom : F.IsHomogeneous 3) (s x : Vec k n) :
    x ⬝ᵥ hessian F s *ᵥ x = 2*eval x (polar F s) := by
  rw [← cubicHessianMap_apply hom]
  exact (quadricHessian_spec (cubicPolar_homogeneous hom s)).2.2 x

/-- The two coordinate squares occur among the outputs. Their common
zero set in the binary normal plane is the origin, so the reduced
singular locus of the hyperplane section is precisely S. -/
theorem fullBinaryOutput_intrinsicSpan {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A E S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    (output : fullBinaryOutput F E S H) :
    (S : Set (Vec k n))={x | x ∈ H ∧ ∀ w ∈ H, eval x (polar F w)=0} := by
  obtain ⟨_,sh,_,L,u,_,onto,kerL,_,value⟩ := output
  ext x
  constructor
  · exact fun xs ↦ ⟨sh xs,fun w hw ↦ normalFlag_sectionTangents flag xs hw⟩
  rintro ⟨xh,sing⟩
  let x' : H := ⟨x,xh⟩
  apply (kerL x').mp
  have zero (q : Vec k 3) : L x' ⬝ᵥ binarySymmetricEntries q *ᵥ L x'=0 := by
    obtain ⟨s,eq⟩ := onto q
    rw [← eq,← value,diagonalPolar hom,sing s.val (sh s.property),mul_zero]
  have first := zero ![1,0,0]
  have last := zero ![0,0,1]
  simp [binarySymmetricEntries,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at first last
  exact funext fun i ↦ Fin.cases first (fun j ↦ Fin.fin_one_eq_zero j ▸ last) i

/-- The kernel of the three outputs equals the full section vertex, and
has codimension three in S. -/
theorem fullBinaryOutput_sectionVertex_of_odd [Infinite k] [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A E S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    (output : fullBinaryOutput F E S H) :
    sectionVertexSpace F H=E ∧ finrank k E+3=finrank k S := by
  have span := fullBinaryOutput_intrinsicSpan hom flag output
  obtain ⟨es,sh,_,L,u,surL,surU,_,ku,value⟩ := output
  have eS : sectionVertexSpace F H ≤ S := fun x hx ↦ (Set.ext_iff.mp span x).mpr
    ⟨hx.1,fun w hw ↦ sectionVertex_tangentVanishing_of_odd hom hx hw⟩
  have ker : u.ker.map S.subtype=E := by
    ext x
    exact ⟨fun ⟨s,hs,eq⟩ ↦ eq ▸ (ku s).mp hs,fun xs ↦ ⟨⟨x,es xs⟩,(ku _).mpr xs,rfl⟩⟩
  refine ⟨le_antisymm ?_ ?_,?_⟩
  · intro s hs
    let s' : S := ⟨s,eS hs⟩
    apply (ku s').mp
    have zero (x y : Vec k 2) : x ⬝ᵥ binarySymmetricEntries (u s') *ᵥ y=0 := by
      obtain ⟨w,rfl⟩ := surL x
      obtain ⟨z,rfl⟩ := surL y
      rw [← value,cubicHessian_mul_swap hom s'.val z.val,hessian_doublePolar]
      exact polar_vanishes_on_subspace (F:=polar F s) (U:=H) hs.2 w.property z.val z.property
    have entry (i j : Fin 2) : binarySymmetricEntries (u s') i j=0 := by
      simpa [mulVec_single_one,Matrix.col_apply] using zero (Pi.single i 1) (Pi.single j 1)
    ext i
    fin_cases i
    · exact entry 0 0
    · exact entry 0 1
    · exact entry 1 1
  · intro s hs
    let s' : S := ⟨s,es hs⟩
    refine ⟨sh (es hs),?_⟩
    intro x hx
    have v := value s' ⟨x,hx⟩ ⟨x,hx⟩
    rw [diagonalPolar hom,(ku s').mpr hs] at v
    have m : binarySymmetricEntries (0 : Vec k 3)=0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    exact (mul_eq_zero.mp (v.trans (by rw [m,zero_mulVec,dotProduct_zero]))).resolve_left (NeZero.ne (2:k))
  · rw [← ker,Submodule.finrank_map_subtype_eq]
    have h := u.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surU,finrank_top,finrank_fin_fun] at h
    omega

/-- The kernel of the three outputs equals the full section vertex, and
has codimension three in S. -/
theorem fullBinaryOutput_sectionVertex [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A E S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    (output : fullBinaryOutput F E S H) :
    sectionVertexSpace F H=E ∧ finrank k E+3=finrank k S :=
  fullBinaryOutput_sectionVertex_of_odd hom flag output

end DimensionGrowth
