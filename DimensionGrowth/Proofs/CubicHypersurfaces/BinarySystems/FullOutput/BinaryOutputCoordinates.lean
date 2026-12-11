/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputDeterminant
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinarySectionDiscriminant
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces

/-! The full space of tangential binary outputs on a single normal flag.
The three coefficients are recovered from the original cubic tensor
on two lifts. Only linear algebra over the field of the flag is used. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

structure BinaryOutputCoordinates {k : Type} [Field k] {n : ℕ} (F : Poly k n)
    (S H : Submodule k (Vec k n)) where
  normal : H →ₗ[k] Vec k 2
  output : S →ₗ[k] Vec k 3
  normal_surjective : Function.Surjective normal
  normal_kernel : ∀ x : H, normal x=0 ↔ x.val ∈ S
  output_kernel : ∀ s : S, output s=0 ↔ s.val ∈ sectionVertexSpace F H
  tensor : ∀ (s : S) (x y : H), x.val ⬝ᵥ hessian F s.val *ᵥ y.val =
    normal x ⬝ᵥ binarySymmetricEntries (output s) *ᵥ normal y

/-- The binary tensor is formed on H/S. Its kernel in S is precisely
the intersection with the original section vertex. -/
theorem normalFlag_binaryOutputCoordinates_of_odd {k : Type} [Field k] [Infinite k] [NeZero (2:k)] {n R : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    (width : finrank k S+2=finrank k H) : Nonempty (BinaryOutputCoordinates F S H) := by
  let U := S.comap H.subtype
  have inside := flag.2.1
  have dimU : finrank k U=finrank k S := by
    rw [← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype,inf_eq_right.mpr inside]
  have dim := U.finrank_quotient_add_finrank
  let e := (finBasisOfFinrankEq k (H ⧸ U) (show finrank k (H ⧸ U)=2 by omega)).equivFun
  let L := e.toLinearMap.comp U.mkQ
  have onto : Function.Surjective L := e.surjective.comp U.mkQ_surjective
  have ker (x : H) : L x=0 ↔ x.val ∈ S := by
    change e (U.mkQ x)=0 ↔ x∈U
    rw [e.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero U
  obtain ⟨J,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let X (i : Fin 2) : Vec k n := (J (Pi.single i 1)).val
  let u := (binaryHessianRows F X).mulVecLin.comp S.subtype
  have rest (x : H) : (x - J (L x)).val ∈ S := (ker _).mp (by
    rw [map_sub,show L (J (L x))=L x from DFunLike.congr_fun right _,sub_self])
  obtain ⟨_,_,_,y,Q,_,sym,hyper,grad,_,_⟩ := flag
  have orth (s : S) (x : H) (v : Vec k n) (hs : v∈S) : x.val ⬝ᵥ hessian F s.val *ᵥ v=0 := by
    rw [normalGradient_hessianPair hom sym grad s.property hs,dotProduct_smul,dotProduct_comm x.val y,
      show y ⬝ᵥ x.val=0 from (Set.ext_iff.mp hyper _).mp x.property,smul_zero]
  have projected (s : S) (x v : H) : x.val ⬝ᵥ hessian F s.val *ᵥ v.val =
      x.val ⬝ᵥ hessian F s.val *ᵥ (J (L v)).val := by
    have z := orth s x _ (rest v)
    change x.val ⬝ᵥ hessian F s.val *ᵥ (v.val-(J (L v)).val)=0 at z
    rwa [mulVec_sub,dotProduct_sub,sub_eq_zero] at z
  have expand (z : Vec k 2) : (J z).val=z 0 • X 0+z 1 • X 1 := by
    have eq : z=z 0 • Pi.single 0 1+z 1 • Pi.single 1 1 := by ext i; fin_cases i <;> simp
    exact (congrArg (fun v ↦ (J v).val) eq).trans (by rw [map_add,map_smul,map_smul]; rfl)
  have triple (s : S) (i j : Fin 2) : (hessian F (X i) *ᵥ X j) ⬝ᵥ s.val =
      X i ⬝ᵥ hessian F s.val *ᵥ X j := (dotProduct_comm ..).trans (cubicHessian_triple_swap hom ..)
  have entries (s : S) : u s = ![X 0 ⬝ᵥ hessian F s.val *ᵥ X 0,
      X 0 ⬝ᵥ hessian F s.val *ᵥ X 1,X 1 ⬝ᵥ hessian F s.val *ᵥ X 1] := by
    ext i; fin_cases i
    · exact triple s 0 0
    · exact triple s 0 1
    · exact triple s 1 1
  have value (s : S) (x z : H) : x.val ⬝ᵥ hessian F s.val *ᵥ z.val =
      L x ⬝ᵥ binarySymmetricEntries (u s) *ᵥ L z := by
    calc
      _ = (J (L z)).val ⬝ᵥ hessian F s.val *ᵥ x.val := (projected s x z).trans (hessian_isSymm F s.val).dotProduct_mulVec_comm
      _ = (J (L x)).val ⬝ᵥ hessian F s.val *ᵥ (J (L z)).val := (projected s _ x).trans (hessian_isSymm F s.val).dotProduct_mulVec_comm
      _ = _ := by
        rw [expand,expand,entries]
        simp only [mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,
          smul_eq_mul,(hessian_isSymm F s.val).dotProduct_mulVec_comm (x:=X 1) (y:=X 0)]
        simp [binarySymmetricEntries,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
        ring
  refine ⟨⟨L,u,onto,ker,?_,value⟩⟩
  intro s
  constructor
  · intro z
    refine ⟨inside s.property,fun x hx ↦ ?_⟩
    have eq := value s ⟨x,hx⟩ ⟨x,hx⟩
    have diag : x ⬝ᵥ hessian F s.val *ᵥ x=2*eval x (polar F s.val) := by
      rw [← cubicHessianMap_apply hom]; exact (quadricHessian_spec (cubicPolar_homogeneous hom s.val)).2.2 x
    have matrixZero : binarySymmetricEntries (0 : Vec k 3)=0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [z,matrixZero,zero_mulVec,dotProduct_zero] at eq
    exact (mul_eq_zero.mp (diag.symm.trans eq)).resolve_left (NeZero.ne (2:k))
  · intro hs
    have vanish (i j : Fin 2) : X i ⬝ᵥ hessian F s.val *ᵥ X j=0 := by
      rw [cubicHessian_mul_swap hom,hessian_doublePolar]
      exact polar_vanishes_on_subspace hs.2 (J _).property _ (J _).property
    rw [entries,vanish,vanish,vanish]
    ext i; fin_cases i <;> rfl

theorem normalFlag_binaryOutputCoordinates {k : Type} [Field k] [CharZero k] {n R : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    (width : finrank k S+2=finrank k H) : Nonempty (BinaryOutputCoordinates F S H) :=
  normalFlag_binaryOutputCoordinates_of_odd hom flag width

theorem BinaryOutputCoordinates.rank_add_vertex {k : Type} [Field k] {n : ℕ} {F : Poly k n}
    {S H : Submodule k (Vec k n)} (P : BinaryOutputCoordinates F S H) :
    finrank k P.output.range + finrank k (S ⊓ sectionVertexSpace F H : Submodule k (Vec k n))=finrank k S := by
  have ker : P.output.ker.map S.subtype = S ⊓ sectionVertexSpace F H := by
    ext x
    exact ⟨fun ⟨s,hs,eq⟩ ↦ eq ▸ ⟨s.property,(P.output_kernel s).mp hs⟩,
      fun h ↦ ⟨⟨x,h.1⟩,(P.output_kernel _).mpr h.2,rfl⟩⟩
  rw [← ker,Submodule.finrank_map_subtype_eq]
  exact P.output.finrank_range_add_finrank_ker

theorem BinaryOutputCoordinates.full_of_rank_three {k : Type} [Field k] {n : ℕ} {F : Poly k n}
    {A S H : Submodule k (Vec k n)} {R : ℕ} (P : BinaryOutputCoordinates F S H) (flag : normalFlag F A S H R)
    (rank : finrank k P.output.range=3) : fullBinaryOutput F (S ⊓ sectionVertexSpace F H) S H := by
  have onto := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (rank.trans (finrank_fin_fun _).symm))
  exact ⟨inf_le_left,flag.2.1,flag.2.2.1,P.normal,P.output,P.normal_surjective,onto,P.normal_kernel,
    fun s ↦ (P.output_kernel s).trans (and_iff_right s.property).symm,P.tensor⟩

end DimensionGrowth
