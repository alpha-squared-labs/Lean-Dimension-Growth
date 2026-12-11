/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreQuadraticFrame
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitAlignedTransport
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Descent of the output coordinates in a Segre model. Independent
homogeneous quadrics have spanning rational values over every finite field. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k]

/-- Actual quadratic values span the coefficient space over every ground field. -/
theorem normalQuadrics_spanValues {n f : ℕ} (H : NormalForms k n f) :
    Submodule.span k (Set.range H.mapValue)=⊤ := by
  classical
  let W := Submodule.span k (Set.range H.mapValue)
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply eq_bot_iff.mpr
  intro d hd
  let c := (dotProductEquiv k (Fin f)).symm d
  have read (v : Vec k f) : dot c v = d v := DFunLike.congr_fun ((dotProductEquiv k (Fin f)).apply_symm_apply d) v
  let G := ∑ i, c i • H.outputs i
  have hom : G.IsHomogeneous 2 := (homogeneousSubmodule (Fin n) k 2).sum_mem fun i _ ↦
    (homogeneousSubmodule (Fin n) k 2).smul_mem (c i) (H.quadratic i)
  have zero : G=0 := hom.eq_zero_of_forall_eval_eq_zero_of_le_card (fun x ↦ by
    have h := (W.mem_dualAnnihilator d).mp hd (H.mapValue x) (Submodule.subset_span (Set.mem_range_self x))
    rw [←read] at h
    simpa only [G,smul_eq_C_mul,map_sum,map_mul,eval_C,dot,NormalForms.mapValue] using h) (by
      rcases finite_or_infinite k with h|h
      · letI := Fintype.ofFinite k
        rw [Cardinal.mk_fintype];exact_mod_cast (Fintype.one_lt_card (α:=k))
      · exact Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp h))
  have cz : c=0 := funext (Fintype.linearIndependent_iff.mp H.independent c zero)
  change d=0
  exact (dotProductEquiv k (Fin f)).symm.injective (cz.trans (map_zero _).symm)

private theorem factorThroughBinary {L : Type} [Field L] (C D : Vec L 4 →ₗ[L] Vec L 2)
    (onto : Function.Surjective C) (ker : D.ker=C.ker) :
    ∃ A : Vec L 2 ≃ₗ[L] Vec L 2,∀ x,A (C x)=D x := by
  obtain ⟨R,inv⟩ := C.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have right (z : Vec L 2) : C (R z)=z := DFunLike.congr_fun inv z
  let T := D.comp R
  have inj : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun x hx ↦ by
    have van : R x∈C.ker := ker ▸ (show R x∈D.ker from hx)
    exact (right x).symm.trans van
  refine ⟨LinearEquiv.ofBijective T ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩,fun x ↦ ?_⟩
  have inKer : R (C x)-x∈C.ker := by rw [LinearMap.mem_ker,map_sub,right,sub_self]
  have same : R (C x)-x∈D.ker := ker.symm ▸ inKer
  exact sub_eq_zero.mp ((D.map_sub ..).symm.trans same)

/-- Changing the two binary quotient maps without changing their
kernels induces an invertible change of all four quadratic outputs. -/
theorem segreFactor_outputFrame (N : NormalForms k 4 4) (S V : Vec k 4 ≃ₗ[k] Vec k 4)
    (values : ∀ x,V (N.mapValue x)=segreFourValues (S x)) (P Q : Vec k 4 →ₗ[k] Vec k 2)
    (left : P.ker=(segreFactor S false).ker) (right : Q.ker=(segreFactor S true).ker) :
    ∃ T : Vec k 4 ≃ₗ[k] Vec k 4,∀ x,T (N.mapValue x)=binarySegre (P x) (Q x) := by
  obtain ⟨A,first⟩ := factorThroughBinary (segreFactor S false) P (segreFactor_surjective S false) left
  obtain ⟨B,second⟩ := factorThroughBinary (segreFactor S true) Q (segreFactor_surjective S true) right
  let J := (splitMatrixOfVector.trans (splitMatrixChange A B)).trans splitMatrixOfVector.symm
  refine ⟨V.trans J,fun x ↦ ?_⟩
  have matrix (a b : Vec k 2) : splitMatrixOfVector (binarySegre a b)=vecMulVec a b := by
    ext i j;fin_cases i <;> fin_cases j <;> rfl
  have coord : segreFourValues (S x)=binarySegre (segreFactor S false x) (segreFactor S true x) := by
    funext i;fin_cases i <;> rfl
  change J (V (N.mapValue x))=_
  rw [values,coord]
  apply splitMatrixOfVector.injective
  change splitMatrixOfVector (splitMatrixOfVector.symm (splitMatrixChange A B (splitMatrixOfVector _)))=_
  rw [LinearEquiv.apply_symm_apply,matrix,matrix,splitMatrixChange_pure,first,second]

/-- If the values of the geometric output frame on original points
belong to a specified intermediate field, its whole linear map descends
there, with trivial kernel. -/
theorem segreFactor_liftOutput [Fintype k] {E : Type} [Field E] [Algebra k E]
    (φ : E →ₐ[k] Alg k) (H : NormalForms k 4 4) (N : NormalForms (Alg k) 4 4)
    (defined : ∀ i,N.outputs i=geometric (H.outputs i)) (T : Vec (Alg k) 4 ≃ₗ[Alg k] Vec (Alg k) 4)
    (Y : Vec k 4 → Vec E 4) (receives : ∀ x,T (N.mapValue (extendVec (algebraMap k (Alg k)) x))=extendVec φ.toRingHom (Y x)) :
    ∃ U : Vec k 4 →ₗ[k] Vec E 4,Function.Injective U ∧ (∀ x,U (H.mapValue x)=Y x) ∧
      ∀ z,extendVec φ.toRingHom (U z)=T (extendVec (algebraMap k (Alg k)) z) := by
  let K := Alg k
  let ι := algebraMap k K
  let ext : Vec k 4 →ₗ[k] Vec K 4 := LinearMap.pi fun i ↦ (Algebra.linearMap k K).comp (LinearMap.proj i)
  let incl : Vec E 4 →ₗ[k] Vec K 4 := LinearMap.pi fun i ↦ φ.toLinearMap.comp (LinearMap.proj i)
  let D := (T.toLinearMap.restrictScalars k).comp ext
  have incl_inj : Function.Injective incl := fun _ _ same ↦ funext fun i ↦ φ.injective (congrFun same i)
  obtain ⟨R,left⟩ := incl.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr incl_inj)
  let U := R.comp D
  have read (x : Vec k 4) : D (H.mapValue x)=incl (Y x) := by
    have original : extendVec ι (H.mapValue x)=N.mapValue (extendVec ι x) := by
      funext i
      change ι (eval x (H.outputs i))=eval _ (N.outputs i)
      rw [defined];exact MvPolynomial.map_eval .. 
    exact (congrArg T original).trans (receives x)
  have over (z : Vec k 4) : D z∈incl.range := by
    have le : Submodule.span k (Set.range H.mapValue) ≤ incl.range.comap D := Submodule.span_le.mpr (by
      rintro _ ⟨x,rfl⟩;exact ⟨Y x,(read x).symm⟩)
    exact le ((normalQuadrics_spanValues H).symm ▸ Submodule.mem_top (R:=k) (x:=z))
  have eq (z : Vec k 4) : incl (U z)=D z := by
    obtain ⟨w,v⟩ := over z
    change incl (R (D z))=D z
    rw [←v,show R (incl w)=w from DFunLike.congr_fun left w]
  refine ⟨U,fun x y same ↦ ?_,fun x ↦ incl_inj ((eq _).trans (read x)),eq⟩
  have all := T.injective ((eq x).symm.trans ((congrArg incl same).trans (eq y)))
  exact funext fun i ↦ ι.injective (congrFun all i)

end DimensionGrowth
