/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.DoubleDet
public import DimensionGrowth.Sharp.VertexRange
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputCoordinates
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinarySectionDiscriminant
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! The two normal coordinates of a double space and the binary Hessian.
We keep the entire kernel of the normal map, including the vertex. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.SharpDouble
variable {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n} {S : Submodule k (Vec k n)}

structure Pencil {k : Type} [Field k] {n : ℕ} (F : Poly k n) (S : Submodule k (Vec k n)) where
  L : Vec k n →ₗ[k] Vec k 2
  D : Vec k n →ₗ[k] Vec k 3
  onto : Function.Surjective L
  ker : L.ker = S
  value : ∀ s ∈ S, ∀ x y, x ⬝ᵥ hessian F s *ᵥ y = L x ⬝ᵥ binarySymmetricEntries (D s) *ᵥ L y

omit [CharZero k] in
theorem vanish {x : Vec k n} (hx : x ∈ singularCone F) (v : Vec k n) : eval x (polar F v) = 0 := by
  simp [polar,map_sum,smul_eq_C_mul,hx.2]

theorem pencil (hom : F.IsHomogeneous 3) (dim : finrank k S + 2 = n)
    (sing : (S:Set _) ⊆ singularCone F) : Nonempty (Pencil F S) := by
  have d := S.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at d
  let e := (finBasisOfFinrankEq k (Vec k n ⧸ S) (show finrank k (Vec k n ⧸ S)=2 by omega)).equivFun
  let L := e.toLinearMap.comp S.mkQ
  have onto : Function.Surjective L := e.surjective.comp S.mkQ_surjective
  have ker : L.ker = S := by
    ext x
    change e (S.mkQ x)=0 ↔ x∈S
    rw [e.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero S
  obtain ⟨J,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let X (i : Fin 2) := J (Pi.single i 1)
  let u := (binaryHessianRows F X).mulVecLin
  refine ⟨⟨L,u,onto,ker,?_⟩⟩
  intro s hs x z
  have rest (v) : v - J (L v) ∈ S := by
    rw [←ker,LinearMap.mem_ker,map_sub,show L (J (L v))=L v from DFunLike.congr_fun right _,sub_self]
  have orth (w v : Vec k n) (hv : v∈S) : w ⬝ᵥ hessian F s *ᵥ v=0 := by
    rw [(hessian_isSymm F s).dotProduct_mulVec_comm,hessian_doublePolar]
    exact polar_vanishes_on_subspace (F:=polar F w) (fun _ h ↦ vanish (sing h) w) hv s hs
  have projected (w v : Vec k n) : w ⬝ᵥ hessian F s *ᵥ v = w ⬝ᵥ hessian F s *ᵥ J (L v) := by
    have h := orth w _ (rest v)
    rwa [mulVec_sub,dotProduct_sub,sub_eq_zero] at h
  have expand (t : Vec k 2) : J t=t 0 • X 0+t 1 • X 1 := by
    have eq : t=t 0 • Pi.single 0 1+t 1 • Pi.single 1 1 := by ext i; fin_cases i <;> simp
    exact (congrArg J eq).trans (by rw [map_add,map_smul,map_smul])
  have triple (i j : Fin 2) : (hessian F (X i) *ᵥ X j) ⬝ᵥ s =
      X i ⬝ᵥ hessian F s *ᵥ X j := (dotProduct_comm ..).trans (cubicHessian_triple_swap hom ..)
  have entries : u s = ![X 0 ⬝ᵥ hessian F s *ᵥ X 0,
      X 0 ⬝ᵥ hessian F s *ᵥ X 1,X 1 ⬝ᵥ hessian F s *ᵥ X 1] := by
    ext i; fin_cases i
    · exact triple 0 0
    · exact triple 0 1
    · exact triple 1 1
  calc
    _ = J (L z) ⬝ᵥ hessian F s *ᵥ x := (projected x z).trans (hessian_isSymm F s).dotProduct_mulVec_comm
    _ = J (L x) ⬝ᵥ hessian F s *ᵥ J (L z) := (projected _ x).trans (hessian_isSymm F s).dotProduct_mulVec_comm
    _ = _ := by
      rw [expand,expand,entries]
      simp only [mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,
        smul_eq_mul,(hessian_isSymm F s).dotProduct_mulVec_comm (x:=X 1) (y:=X 0)]
      simp [binarySymmetricEntries,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
      ring

namespace Pencil
variable (M : Pencil F S)
include M

omit [CharZero k] in
theorem diag (hom : F.IsHomogeneous 3) {s : Vec k n} (hs : s ∈ S) (x : Vec k n) :
    2*eval x (polar F s) = M.L x ⬝ᵥ binarySymmetricEntries (M.D s) *ᵥ M.L x := by
  rw [←M.value s hs,←cubicHessianMap_apply hom]
  exact ((quadricHessian_spec (cubicPolar_homogeneous hom s)).2.2 x).symm

theorem kern (hom : F.IsHomogeneous 3) :
    ((M.D.domRestrict S).ker.map S.subtype : Set _) ⊆ vertex F := by
  rintro _ ⟨s,hs,rfl⟩
  change M.D s.val = 0 at hs
  change polar F s.val = 0
  apply MvPolynomial.funext
  intro x
  have z := M.diag hom s.property x
  have matrixZero : binarySymmetricEntries (0 : Vec k 3)=0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hs,matrixZero,zero_mulVec,dotProduct_zero] at z
  rw [map_zero]
  exact (mul_eq_zero.mp z).resolve_left (by norm_num)

theorem rank (hom : F.IsHomogeneous 3) (dim : finrank k S + 2 = n) (hi : 5 ≤ effective F) :
    effective F = 5 ∧ (∀ t, ∃ s ∈ S, M.D s = t) ∧
    ((M.D.domRestrict S).ker.map S.subtype : Set _) = vertex F := by
  let V := (Fintype.linearCombination k fun i ↦ pderiv i F).ker
  let D := M.D.domRestrict S
  let W := D.ker.map S.subtype
  have sub : W ≤ V := (M.kern hom).trans (vertex_kernel_rank F).1.le
  have r := D.finrank_range_add_finrank_ker
  have rW : finrank k W = finrank k D.ker := Submodule.finrank_map_subtype_eq S _
  have rV : effective F + finrank k V = n := (vertex_kernel_rank F).2
  have le : finrank k W ≤ finrank k V := Submodule.finrank_mono sub
  have top := D.range.finrank_le.trans_eq (finrank_fin_fun k)
  refine ⟨by omega,?_,?_⟩
  · have all := LinearMap.range_eq_top.mp (show D.range = ⊤ from
      Submodule.eq_top_of_finrank_eq (by rw [finrank_fin_fun]; omega))
    intro t
    obtain ⟨s,eq⟩ := all t
    exact ⟨s.val,s.property,eq⟩
  · have same : finrank k W = finrank k V := by omega
    have e : W = V := Submodule.eq_of_le_of_finrank_eq sub same
    exact (congrArg SetLike.coe e).trans (vertex_kernel_rank F).1.symm

theorem intrinsic (hom : F.IsHomogeneous 3) (dim : finrank k S + 2 = n) (hi : 5 ≤ effective F)
    (sing : (S:Set _) ⊆ singularCone F) : (S:Set _) = singularCone F := by
  refine Set.Subset.antisymm sing ?_
  intro x hx
  obtain ⟨_,onto,_⟩ := M.rank hom dim hi
  have zero (q : Vec k 3) : M.L x ⬝ᵥ binarySymmetricEntries q *ᵥ M.L x=0 := by
    obtain ⟨s,hs,rfl⟩ := onto q
    rw [←M.diag hom hs,vanish hx,mul_zero]
  have first := zero ![1,0,0]
  have last := zero ![0,0,1]
  simp [binarySymmetricEntries,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at first last
  rw [←M.ker]
  exact funext fun i ↦ Fin.cases first (fun j ↦ Fin.fin_one_eq_zero j ▸ last) i

end Pencil
end DimensionGrowth.SharpDouble
