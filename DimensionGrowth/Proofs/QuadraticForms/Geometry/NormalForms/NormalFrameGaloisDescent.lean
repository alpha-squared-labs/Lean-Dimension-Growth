/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseFrameUniqueness
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseOutputChange
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugatePlanePair
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointZeroSubspace
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Algebra.MvPolynomial.Funext

/-! A stable normal kernel descends the entire normal form over its
field of definition. The original variables may contain arbitrary
vertices. Fixed pivot columns rigidify the remaining coordinate choices. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {f t n : ℕ}

private theorem normalFrameKernel_galois (A : Matrix (Fin (f+t)) (Fin n) (Alg k))
    (σ : Alg k ≃ₐ[k] Alg k) : geometricPlaneAction n σ (frameNormalMap A).ker=(frameNormalMap (A.map σ.toRingHom)).ker := by
  have read (x : Vec (Alg k) n) :
      frameNormalMap (A.map σ.toRingHom) (extendVec σ.toRingHom x)=extendVec σ.toRingHom (frameNormalMap A x) := by
    funext i
    exact (σ.toRingHom.map_mulVec (A.submatrix (Fin.natAdd f) id) x i).symm
  ext x
  change (x∈extendVec σ.toRingHom '' ((frameNormalMap A).ker : Set _)) ↔ _
  constructor
  · rintro ⟨y,hy,rfl⟩
    change frameNormalMap (A.map σ.toRingHom) (extendVec σ.toRingHom y)=0
    rw [read,LinearMap.mem_ker.mp hy]
    exact funext fun _ ↦ σ.map_zero
  · intro hx
    let y := extendVec σ.symm.toRingHom x
    have eq : extendVec σ.toRingHom y=x := funext fun i ↦ σ.apply_symm_apply (x i)
    refine ⟨y,?_,eq⟩
    have z := (read y).symm.trans (eq ▸ LinearMap.mem_ker.mp hx)
    exact funext fun i ↦ σ.injective ((congrFun z i).trans σ.map_zero.symm)

private theorem fixedPolynomial_descends [IsGalois k (Alg k)] (Q : Poly (Alg k) t)
    (fixed : ∀ σ : Alg k ≃ₐ[k] Alg k,map σ.toRingHom Q=Q) : ∃ q : Poly k t,geometric q=Q := by
  apply mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  obtain ⟨d,_,rfl⟩ := mem_coeffs_iff.mp hc
  exact (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ ↦
    (coeff_map σ.toRingHom Q d).symm.trans (congrArg (fun P : Poly (Alg k) t ↦ P.coeff d) (fixed σ))

private theorem matrixSurjective_of_geometric (A : Matrix (Fin f) (Fin n) k)
    (sur : Function.Surjective (A.map (algebraMap k (Alg k))).mulVecLin) : Function.Surjective A.mulVecLin := by
  let φ := algebraMap k (Alg k)
  let D := A.map φ
  have ind : LinearIndependent (Alg k) D.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,D.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp sur])
  apply LinearIndependent.mulVec_surjective
  refine Fintype.linearIndependent_iff.mpr fun c hz i ↦ φ.injective ?_
  rw [map_zero]
  apply Fintype.linearIndependent_iff.mp ind (fun i ↦ φ (c i)) _ i
  funext j
  have eq := congrArg φ (congrFun hz j)
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,map_sum,map_mul,map_zero,D,
    Matrix.row_apply,Matrix.map_apply] using eq

private theorem normalizedFrame_descends [IsGalois k (Alg k)] (F : Poly k n)
    (R : Matrix (Fin (f+t)) (Fin n) (Alg k)) (N : NormalForms (Alg k) t f)
    (u : Fin t → Fin n) (v : Fin f → Fin n) (pivot : normalFramePivot R u v)
    (onto : Function.Surjective R.mulVecLin) (phase : geometric F=normalFramePolynomial R N.outputs N.residual)
    (stable : ∀ σ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction n σ (frameNormalMap R).ker=(frameNormalMap R).ker) :
    ∃ H : NormalForms k t f,H.hasModel F := by
  let φ := algebraMap k (Alg k)
  have fixed (σ : Alg k ≃ₐ[k] Alg k) : R=R.map σ.toRingHom ∧ N.outputs=(fun i ↦ map σ.toRingHom (N.outputs i)) ∧
      N.residual=map σ.toRingHom N.residual := by
    have piv : normalFramePivot (R.map σ.toRingHom) u v := by
      have unit {d : ℕ} (i j : Fin d) : σ ((1:Mat (Alg k) d) i j)=(1:Mat (Alg k) d) i j := by
        by_cases ij : i=j <;> simp [Matrix.one_apply,ij]
      exact ⟨fun i j ↦ (congrArg σ (pivot.1 i j)).trans (unit i j),
        fun i j ↦ (congrArg σ (pivot.2.1 i j)).trans σ.map_zero,fun i j ↦ (congrArg σ (pivot.2.2 i j)).trans (unit i j)⟩
    apply normalFramePivot_unique R _ u v pivot piv _ _ _ _ N.independent
      ((stable σ).symm.trans (normalFrameKernel_galois R σ))
    rw [←normalFramePolynomial_map,←phase,geometric,MvPolynomial.map_map]
    exact congrArg (fun h : k →+* Alg k ↦ map h F) (RingHom.ext fun x ↦ (σ.commutes x).symm)
  have entry (i j) : R i j∈Set.range φ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    (fun σ ↦ (congrFun (congrFun (fixed σ).1 i) j).symm)
  choose entries hb using entry
  let B : Matrix (Fin (f+t)) (Fin n) k := Matrix.of entries
  have matrix : B.map φ=R := Matrix.ext hb
  choose q hq using fun i ↦ fixedPolynomial_descends (N.outputs i) (fun σ ↦ (congrFun (fixed σ).2.1 i).symm)
  obtain ⟨g,hg⟩ := fixedPolynomial_descends N.residual (fun σ ↦ (fixed σ).2.2.symm)
  have hom {d : ℕ} (P : Poly k t) (h : (geometric P).IsHomogeneous d) : P.IsHomogeneous d := by
    intro i hi
    exact h (by simpa only [geometric,coeff_map,map_ne_zero] using hi)
  have ind : LinearIndependent k q := by
    refine Fintype.linearIndependent_iff.mpr fun c hz i ↦ φ.injective ?_
    rw [map_zero]
    apply Fintype.linearIndependent_iff.mp N.independent (fun j ↦ φ (c j)) _ i
    simpa only [←hq,geometric,smul_eq_C_mul,map_sum,map_mul,map_C,map_zero,φ] using congrArg (map φ) hz
  let H : NormalForms k t f := ⟨q,fun i ↦ hom _ ((hq i).symm ▸ N.quadratic i),ind,g,hom _ (hg.symm ▸ N.cubic)⟩
  have eq : F=normalFramePolynomial B q g := by
    apply MvPolynomial.map_injective φ φ.injective
    rw [normalFramePolynomial_map,matrix,show (fun i ↦ map φ (q i))=N.outputs from funext hq,
      show map φ g=N.residual from hg]
    exact phase
  let E := splitEndpointCoordinates k f t
  refine ⟨H,E.toLinearMap.comp (Matrix.mulVecLin B),E.surjective.comp (matrixSurjective_of_geometric B (matrix ▸ onto)),fun x ↦ ?_⟩
  rw [eq,normalFramePolynomial_eval]
  rfl

/-- A normal model whose free plane is Galois-stable has a presentation
of the same output and normal ranks over the ground field, including
all original vertex directions. -/
theorem normalForms_descend_of_stableKernel [IsGalois k (Alg k)] {F : Poly k n} (M : NormalForms (Alg k) t f)
    (L : Vec (Alg k) n →ₗ[Alg k] Vec (Alg k) f × Vec (Alg k) t) (onto : Function.Surjective L)
    (phase : ∀ x,eval x (geometric F)=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    (stable : ∀ σ : Alg k ≃ₐ[k] Alg k,let U := ((LinearMap.snd (Alg k) (Vec (Alg k) f) (Vec (Alg k) t)).comp L).ker
      geometricPlaneAction n σ U=U) : ∃ H : NormalForms k t f,H.hasModel F := by
  let E := splitEndpointCoordinates (Alg k) f t
  let P := E.symm.toLinearMap.comp L
  let A := P.toMatrix'
  have sur : Function.Surjective A.mulVecLin := by
    rw [show A.mulVecLin=P from LinearMap.mulVecLin_toMatrix' P]
    exact E.symm.surjective.comp onto
  have read (x) : E (A *ᵥ x)=L x := (congrArg E (P.toMatrix'_mulVec x)).trans (E.apply_symm_apply _)
  obtain ⟨u,v,R,S,B,T,su,tu,full,pivot,blocks⟩ := normalFramePivots_exist A sur
  obtain ⟨N,_,_,normal⟩ := M.changeBlocks S B T su tu
  have eq : geometric F=normalFramePolynomial R N.outputs N.residual := by
    apply MvPolynomial.funext
    intro x
    rw [phase,←read,normalFramePolynomial_eval]
    change dot (front (A *ᵥ x)) (M.mapValue (back (A *ᵥ x)))+eval (back (A *ᵥ x)) M.residual=_
    rw [(blocks x).1,(blocks x).2]
    exact normal _ _
  have same : (frameNormalMap R).ker=((LinearMap.snd (Alg k) (Vec (Alg k) f) (Vec (Alg k) t)).comp L).ker := by
    ext x
    change back (m:=f) (R *ᵥ x)=0 ↔ (L x).2=0
    rw [←read]
    change _ ↔ back (m:=f) (A *ᵥ x)=0
    rw [(blocks x).2]
    exact ⟨fun h ↦ by rw [h,Matrix.mulVec_zero],fun h ↦
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr tu) (h.trans (Matrix.mulVec_zero _).symm)⟩
  exact normalizedFrame_descends F R N u v pivot full eq (fun σ ↦ same ▸ stable σ)

end DimensionGrowth
