/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseResidueBoundary
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicHyperplaneQuadraticExtension
import Mathlib.Combinatorics.Nullstellensatz

/-! Original residue-field coordinates for the marked plane-in-base branch. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The actual marked hyperplane has a ground equation `Y`. The original
cubic is `C(Z) + Y*D` as a polynomial, with an essential, geometrically
squarefree boundary cubic and independent ground coordinates `(Y,Z)`. -/
theorem planeBase_residueQuadraticPresentation {k : Type} [Field k] [Fintype k] (F : Poly k 8)
    (char : 3<ringChar k) (hom : F.IsHomogeneous 3) (cod : singularCodim F 3)
    (shape : geomNormal F 4 4 fun M ↦ containsPlane M.base) :
    ∃ (m : ℕ) (C : Poly k m) (Y : Module.Dual k (Vec k 8)) (Z : Vec k 8 →ₗ[k] Vec k m)
      (D : Poly k 8), (m=2 ∨ m=3) ∧ C.IsHomogeneous 3 ∧ Squarefree (geometric C) ∧ effective C=m ∧
      D.IsHomogeneous 2 ∧ F=linearPullback Z C+functionalPolynomial Y*D ∧
      Function.Surjective (Y.prod Z) ∧ finrank k (Y.prod Z).ker+m+1=8 ∧
      (∀ x,x∈baseSpace Y.ker ↔ (hessian (geometric F) x).rank≤5) ∧
      (∀ x,x∉baseSpace Y.ker → (hessian (geometric F) x).rank=8) := by
  obtain ⟨H,dH,marked,outside,all⟩ := planeBase_residueBoundary F char hom cod shape
  let b := finBasisOfFinrankEq k H dH
  let J := frameEmbedding b
  have range : J.range=H := by simp [J,frameEmbedding,LinearMap.range_comp]
  obtain ⟨v,off⟩ := SetLike.exists_notMem_of_ne_top H (fun eq ↦ by rw [eq,finrank_top,finrank_fin_fun] at dH;omega)
  obtain ⟨m,C,Q,S,branch,back,sectionEq,hC,red,essential⟩ := all b
  obtain ⟨T,D,dD,coords,expansion⟩ := cubic_hyperplaneQuadraticExtension char hom J (frameEmbedding_injective b) v (range ▸ off)
  let rest := LinearMap.funLeft k k (Fin.succ : Fin 7 → Fin 8)
  let Y := (LinearMap.proj (0:Fin 8)).comp T.symm.toLinearMap
  let Z := Q.comp (rest.comp T.symm.toLinearMap)
  let E := linearPullback T.symm.toLinearMap D
  have independent : Function.Surjective (Y.prod Z) := by
    rintro ⟨a,z⟩
    refine ⟨T (Fin.cons a (S z)),?_⟩
    change ((T.symm (T _)) 0,Q (rest (T.symm (T _))))=(a,z)
    simp [rest,LinearMap.funLeft,back]
  have dimension := (Y.prod Z).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr independent,finrank_top,Module.finrank_prod,Module.finrank_self,
    Module.finrank_fin_fun,Module.finrank_fin_fun] at dimension
  have hyperplane : Y.ker=H := by
    ext x
    change (T.symm x) 0=0 ↔ x∈H
    constructor
    · intro zero
      have eq : Fin.cons (0:k) (rest (T.symm x))=T.symm x := by
        funext i
        cases i using Fin.cases <;> simp [rest,LinearMap.funLeft,zero]
      have on := coords 0 (rest (T.symm x))
      rw [eq,T.apply_symm_apply,zero_smul,add_zero] at on
      exact on ▸ range ▸ LinearMap.mem_range_self J _
    · intro member
      obtain ⟨z,rfl⟩ := range ▸ member
      have on := coords 0 z
      rw [zero_smul,add_zero] at on
      rw [←on,T.symm_apply_apply,Fin.cons_zero]
  have hE := homogeneous_linearPullback T.symm.toLinearMap dD
  have size : finrank k (Y.prod Z).ker+m+1=8 := calc
    _ = 1+m+finrank k (Y.prod Z).ker := by omega
    _ = 8 := dimension
  refine ⟨m,C,Y,Z,E,branch,hC,red,essential,hE,?_,independent,size,hyperplane ▸ marked,hyperplane ▸ outside⟩
  have diff := hom.sub ((homogeneous_linearPullback Z hC).add ((functionalPolynomial_hom Y).mul hE))
  have fieldSize : 3<Fintype.card k := char.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero_at_prod_finset _ fun _ ↦ Finset.univ
  · intro i
    exact ((degreeOf_le_totalDegree _ _).trans diff.totalDegree_le).trans_lt (by simpa using fieldSize)
  intro x _
  have atPoint := congrArg (eval (T.symm x)) expansion
  rw [show linearPullback J F=linearPullback Q C from sectionEq] at atPoint
  simp only [eval_linearPullback,map_add,map_mul,eval_X,LinearEquiv.coe_toLinearMap,T.apply_symm_apply] at atPoint
  simp only [map_sub,map_add,map_mul,eval_linearPullback,eval_functionalPolynomial,sub_eq_zero,E]
  exact atPoint

end DimensionGrowth
