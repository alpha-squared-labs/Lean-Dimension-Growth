/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.GeometricSixPlanePair
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixQuaternaryVertexQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient

/-! The Galois pair and both rational subspaces in the original cubic,
with all vertex variables retained. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- In any vertex dimension the orbit still has exactly two members.
Their intersection has codimension five and their sum codimension three
in the original vector space, over the original characteristic-zero field. -/
theorem sixQuaternary_movingOriginalFlag {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
    (geo : geoForm 3 F) (M : NormalForms (Alg k) 4 6) (gen : M.genericallyFinite)
    (L : Vec (Alg k) n →ₗ[Alg k] Vec (Alg k) 6 × Vec (Alg k) 4) (onto : Function.Surjective L)
    (form : ∀ x,eval x (geometric F)=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual) :
    let U := ((LinearMap.snd (Alg k) (Vec (Alg k) 6) (Vec (Alg k) 4)).comp L).ker
    (∃ τ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction n τ U≠U) →
      ∃ σ : Alg k ≃ₐ[k] Alg k,let V := geometricPlaneAction n σ U
        U≠V ∧ (∀ τ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction n τ U=U ∨ geometricPlaneAction n τ U=V) ∧
          ∃ I D : Submodule k (Vec k n),baseSpace I=U⊓V ∧ baseSpace D=U⊔V ∧ finrank k I+5=n ∧ finrank k D+3=n := by
  intro U moved
  let K := Alg k
  obtain ⟨_,G,Q,C,surQ,_,_,_,factor,values⟩ := sixQuaternary_geometricVertexQuotient geo M gen L onto form
  let T := (Q.toMatrix'.map (algebraMap k K)).mulVecLin
  let W := ((LinearMap.snd K (Vec K 6) (Vec K 4)).comp C.toLinearMap).ker
  have surT : Function.Surjective T := geometricQuotient_surjective Q surQ
  have pre : U=W.comap T := by
    ext x
    change (L x).2=0 ↔ (C (T x)).2=0
    rw [factor]
  have act (τ : K ≃ₐ[k] K) : geometricPlaneAction n τ U=(geometricPlaneAction 10 τ W).comap T := by
    rw [pre,geometricPlaneAction_rationalPreimage]
  have small : ∃ τ : K ≃ₐ[k] K,geometricPlaneAction 10 τ W≠W := by
    obtain ⟨τ,mv⟩ := moved
    exact ⟨τ,fun eq ↦ mv ((act τ).trans ((congrArg (Submodule.comap T) eq).trans pre.symm))⟩
  obtain ⟨σ,distinct,orbit,I,D,infimum,sum,ri,rd⟩ := sixQuaternary_movingFlag M C.toLinearMap C.surjective values gen small
  let V := geometricPlaneAction 10 σ W
  have neq : U≠geometricPlaneAction n σ U := fun h ↦ distinct (Submodule.comap_injective_of_surjective surT (pre.symm.trans (h.trans (act σ))))
  have orbit' (τ : K ≃ₐ[k] K) : geometricPlaneAction n τ U=U ∨ geometricPlaneAction n τ U=geometricPlaneAction n σ U := by
    rcases orbit τ with fixed|other
    · exact Or.inl ((act τ).trans ((congrArg (Submodule.comap T) fixed).trans pre.symm))
    exact Or.inr ((act τ).trans ((congrArg (Submodule.comap T) other).trans (act σ).symm))
  have sup : (W⊔V).comap T=W.comap T⊔V.comap T := by
    apply le_antisymm _ (sup_le (Submodule.comap_mono le_sup_left) (Submodule.comap_mono le_sup_right))
    intro x hx
    obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp (show T x∈W⊔V from hx)
    obtain ⟨w,atA⟩ := surT a
    refine Submodule.mem_sup.mpr ⟨w,show T w∈W from atA ▸ ha,x-w,?_,by abel⟩
    change T (x-w)∈V
    rw [map_sub,atA,←eq,add_sub_cancel_left];exact hb
  have all := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surQ,finrank_top,finrank_fin_fun,finrank_fin_fun] at all
  have cI := quotientComap_finrank Q surQ I
  have cD := quotientComap_finrank Q surQ D
  refine ⟨σ,neq,orbit',I.comap Q,D.comap Q,?_,?_,by omega,by omega⟩
  · rw [baseSpace_quotientComap Q surQ,infimum,act σ,pre]
    rfl
  rw [baseSpace_quotientComap Q surQ,sum,act σ,pre];exact sup

end DimensionGrowth
