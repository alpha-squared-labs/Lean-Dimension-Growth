/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernaryImageLineLift
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryProjectionCentre
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryBaseFreeCoordinates
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernarySquareModel
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOneTraceSection
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricGeometry
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryQuadraticSyzygy
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import Mathlib.Algebra.MvPolynomial.Funext

/-! The four independent ternary quadrics are a projection of the full
Veronese cone with a two-dimensional centre. A base-free projection has
no rank-one centre point and its restriction to every source line spans
at least a projective line. -/
public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k]
theorem fourTernary_projectionPencil (T : NormalForms k 3 4) :
    ∃ L : Vec k 6 →ₗ[k] Vec k 4, Function.Surjective L ∧ finrank k L.ker=2 ∧
      ∀ x,L (sixTernarySquare x)=T.mapValue x := by
  let Q := squareNormalForms k
  let E := sixQuadricsEquiv Q
  let P (i : Fin 4) : homogeneousSubmodule (Fin 3) k 2 := ⟨T.outputs i,T.quadratic i⟩
  let A : Matrix (Fin 4) (Fin 6) k := Matrix.of fun i ↦ E.symm (P i)
  have indep : LinearIndependent k A.row := by
    refine Fintype.linearIndependent_iff.mpr fun a van i ↦ Fintype.linearIndependent_iff.mp T.independent a ?_ i
    have h := congrArg (fun z : Vec k 6 ↦ (E z).val) van
    simpa only [Fintype.linearCombination_apply,map_sum,map_smul,show ∀ i,A.row i=E.symm (P i) from fun _ ↦ rfl,
      E.apply_symm_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower,map_zero,ZeroMemClass.coe_zero,P] using h
  let L := A.mulVecLin
  have onto : Function.Surjective L := indep.mulVec_surjective
  have rank := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  change 4+finrank k L.ker=6 at rank
  have width : finrank k L.ker=2 := by omega
  refine ⟨L,onto,width,fun x ↦ funext fun i ↦ ?_⟩
  have val := combination_eval Q (E.symm (P i)) x
  rw [show sixQuadricsEquiv Q (E.symm (P i))=P i from E.apply_symm_apply _] at val
  have sq : Q.mapValue x=sixTernarySquare x := funext fun j ↦ square_eval x j
  rw [sq] at val
  exact val.symm

theorem fourTernary_projectionPencil_rank [IsAlgClosed k] (T : NormalForms k 3 4) (free : T.base=∅)
    (L : Vec k 6 →ₗ[k] Vec k 4) (values : ∀ x,L (sixTernarySquare x)=T.mapValue x)
    (c : Vec k 6) (member : c∈L.ker) (nc : c≠0) : 2≤(sixTernarySymmetric c).rank := by
  by_contra! low
  obtain ⟨j,u,v,uj,eq⟩ := determinantRankOne_normalized (sixTernarySymmetric c) (by omega)
  have sym := symmetricEntries_symm c
  have row (i : Fin 3) : v i=v j*u i := by
    simpa only [eq,vecMulVec_apply,uj,one_mul,mul_comm (u i)] using sym.apply i j
  have eqc : c=v j • sixTernarySquare u := by
    apply sixTernarySymmetric_injective
    rw [map_smul,sixTernarySymmetric_square,eq]
    ext i l
    change u i*v l=v j*(u i*u l)
    rw [row l]; ring
  have ne : v j≠0 := fun z ↦ nc (by simpa only [z,zero_smul] using eqc)
  have zero : L c=0 := member
  rw [eqc,map_smul,values] at zero
  have van := (smul_eq_zero.mp zero).resolve_left ne
  have u0 : u=0 := (T.baseFree_zeroFibre free ▸ (show u∈T.fiber 0 from van) : u∈({0}:Set (Vec k 3)))
  exact zero_ne_one ((congrFun u0 j).symm.trans uj)

theorem NormalForms.baseFree_planeOutput_span [IsAlgClosed k] {f : ℕ} (T : NormalForms k 3 f) (free : T.base=∅)
    (A : Submodule k (Vec k 3)) (two : finrank k A=2) :
    2≤finrank k (Submodule.span k (T.mapValue '' (A : Set (Vec k 3)))) := by
  let E := (finBasisOfFinrankEq k A two).equivFun.symm
  let J := A.subtype.comp E.toLinearMap
  let W := Submodule.span k (T.mapValue '' (A : Set (Vec k 3)))
  have inj : Function.Injective J := A.subtype_injective.comp E.injective
  have values (z : Vec k 2) : T.mapValue (J z)∈W := Submodule.subset_span ⟨_,(E z).property,rfl⟩
  let u : Vec k 2 := ![1,0]
  let y := T.mapValue (J u)
  have ny : y≠0 := by
    intro zero
    have j0 : J u=0 := (T.baseFree_zeroFibre free ▸ (show J u∈T.fiber 0 from zero) : J u∈({0}:Set (Vec k 3)))
    exact one_ne_zero (congrFun (inj (j0.trans J.map_zero.symm)) 0)
  by_contra! low
  change finrank k W<2 at low
  have on : k ∙ y=W := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr (values u))
    (by rw [finrank_span_singleton ny];omega)
  obtain ⟨i,ni⟩ : ∃ i,y i≠0 := by by_contra! all;exact ny (funext all)
  let P := linearPullback J (T.outputs i)
  have roots (x : Vec k 2) (root : eval x P=0) : x=0 := by
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (on.symm ▸ values x)
    have vanish : T.mapValue (J x) i=0 := (eval_linearPullback J x _).symm.trans root
    have zero : a=0 := (mul_eq_zero.mp ((congrFun eq i).trans vanish)).resolve_right ni
    have h : T.mapValue (J x)=0 := eq.symm.trans (by rw [zero,zero_smul])
    have j0 : J x=0 := (T.baseFree_zeroFibre free ▸ (show J x∈T.fiber 0 from h) : J x∈({0}:Set (Vec k 3)))
    exact inj (j0.trans J.map_zero.symm)
  have unit : IsUnit P := binaryForms_relPrime P P (fun x hx _ ↦ roots x hx) dvd_rfl dvd_rfl
  have vanished : eval 0 P=0 := by rw [eval_linearPullback,map_zero];exact congrFun T.quadraticValue_origin i
  exact (unit.map (eval (0 : Vec k 2))).ne_zero vanished

end DimensionGrowth
