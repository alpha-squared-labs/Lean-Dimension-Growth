/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRationalFrame
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugatePlanePair
import all DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularPairDescent
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreAxisParameters

/-! The two intrinsic binary planes of a rational Segre system and
the field of definition of their normalized equations. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- The two quotient maps in a geometric binary frame. -/
def segreFactor (S : Vec k 4 ≃ₗ[k] Vec k 4) (second : Bool) : Vec k 4 →ₗ[k] Vec k 2 :=
  (if second then LinearMap.snd k (Vec k 2) (Vec k 2) else LinearMap.fst k (Vec k 2) (Vec k 2)).comp
    (S.trans (splitEndpointCoordinates k 2 2)).toLinearMap

theorem segreFactor_surjective (S : Vec k 4 ≃ₗ[k] Vec k 4) (second : Bool) :
    Function.Surjective (segreFactor S second) := by
  let T := S.trans (splitEndpointCoordinates k 2 2)
  cases second
  · exact (LinearMap.fst_surjective (R:=k) (M:=Vec k 2) (M₂:=Vec k 2)).comp T.surjective
  · exact (LinearMap.snd_surjective (R:=k) (M:=Vec k 2) (M₂:=Vec k 2)).comp T.surjective

private theorem factor_rank (S : Vec k 4 ≃ₗ[k] Vec k 4) (second : Bool) :
    finrank k (segreFactor S second).ker=2 := by
  have h := (segreFactor S second).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (segreFactor_surjective S second),finrank_top,finrank_fin_fun,finrank_fin_fun] at h
  omega

private theorem factor_zero (S : Vec k 4 ≃ₗ[k] Vec k 4) (x : Vec k 4) :
    segreFourValues (S x)=0 ↔ segreFactor S false x=0 ∨ segreFactor S true x=0 := by
  let T := S.trans (splitEndpointCoordinates k 2 2)
  have asBlocks : S x = segreAxisBlocks false (T x).1 (T x).2 := by
    funext i;fin_cases i <;> rfl
  exact (congrArg (fun a ↦ segreFourValues a=0) asBlocks).to_iff.trans (segreAxis_output_zero ..)

theorem segreFactor_jointKernel (S : Vec k 4 ≃ₗ[k] Vec k 4) {x : Vec k 4}
    (left : segreFactor S false x=0) (right : segreFactor S true x=0) : x=0 := by
  let T := S.trans (splitEndpointCoordinates k 2 2)
  apply T.injective
  rw [map_zero]
  exact Prod.ext left right

/-- The two planes are permuted even when the original geometric
source and output frames have entries in a much larger extension. -/
theorem segreFactor_galoisPair (H : NormalForms k 4 4) (N : NormalForms (Alg k) 4 4)
    (defined : ∀ i,N.outputs i=geometric (H.outputs i))
    (S V : Vec (Alg k) 4 ≃ₗ[Alg k] Vec (Alg k) 4) (value : ∀ x,V (N.mapValue x)=segreFourValues (S x))
    (σ : Alg k ≃ₐ[k] Alg k) :
    let U := (segreFactor S false).ker
    let W := (segreFactor S true).ker
    (geometricPlaneAction 4 σ U=U ∧ geometricPlaneAction 4 σ W=W) ∨
      (geometricPlaneAction 4 σ U=W ∧ geometricPlaneAction 4 σ W=U) := by
  intro U W
  let act := geometricPlaneAction 4 σ
  have intrinsic (x : Vec (Alg k) 4) : N.mapValue x=0 ↔ x∈U ∨ x∈W := by
    rw [←V.map_eq_zero_iff,value,factor_zero]
    rfl
  have moves {x : Vec (Alg k) 4} (hx : x∈U ∨ x∈W) : extendVec σ.toRingHom x∈U ∨ extendVec σ.toRingHom x∈W := by
    apply (intrinsic _).mp
    have van := (intrinsic _).mpr hx
    funext i
    change eval (extendVec σ.toRingHom x) (N.outputs i)=0
    have fixed : MvPolynomial.map σ.toRingHom (N.outputs i)=N.outputs i := by
      rw [defined,geometric,MvPolynomial.map_map]
      exact congrArg (fun f : k →+* Alg k ↦ MvPolynomial.map f (H.outputs i)) (RingHom.ext σ.commutes)
    rw [←fixed]
    change eval (σ.toRingHom ∘ x) (MvPolynomial.map σ.toRingHom (N.outputs i))=0
    rw [←MvPolynomial.map_eval]
    exact (map_eq_zero _).mpr (congrFun van i)
  have perm (s : Bool) : (act (segreFactor S s).ker=U ∨ act (segreFactor S s).ker=W) := by
    have inclusion : (act (segreFactor S s).ker : Set (Vec (Alg k) 4))⊆
        (U : Set (Vec (Alg k) 4)) ∪ (W : Set (Vec (Alg k) 4)) := by
      rintro _ ⟨x,hx,rfl⟩
      exact moves (by cases s <;> first | exact Or.inl hx | exact Or.inr hx)
    have le := plane_le_one_of_union _ U W inclusion
    have dim := (geometricPlaneAction_finrank σ (segreFactor S s).ker).trans (factor_rank S s)
    exact le.imp (fun a ↦ Submodule.eq_of_le_of_finrank_eq a (dim.trans (factor_rank S false).symm))
      (fun a ↦ Submodule.eq_of_le_of_finrank_eq a (dim.trans (factor_rank S true).symm))
  have distinct : U≠W := by
    let v : Vec (Alg k) 2 := ![1,0]
    let T := S.trans (splitEndpointCoordinates (Alg k) 2 2)
    let x := T.symm (0,v)
    have l : x∈U := congrArg Prod.fst (T.apply_symm_apply (0,v))
    have r : segreFactor S true x=v := congrArg Prod.snd (T.apply_symm_apply (0,v))
    intro eq
    exact one_ne_zero (congrFun (r.symm.trans ((eq ▸ l : x∈W) : segreFactor S true x=0)) 0)
  have different := act.injective.ne distinct
  rcases perm false with l|l <;> rcases perm true with r|r
  · exact (different (l.trans r.symm)).elim
  · exact Or.inl ⟨l,r⟩
  · exact Or.inr ⟨l,r⟩
  · exact (different (l.trans r.symm)).elim

end DimensionGrowth
