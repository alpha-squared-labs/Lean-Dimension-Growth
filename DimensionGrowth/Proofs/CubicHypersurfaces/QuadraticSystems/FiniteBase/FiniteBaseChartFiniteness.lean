/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSingularPlanes
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseFrameUniqueness

/-! Finiteness of the normalized presentations of an endpoint incidence estimates for quadratic
outputs cubic on a given pair of pivot charts. The normal kernel is a maximal-dimensional singular
plane of the original cubic even when extra vertex variables occur. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}

omit [CharZero k] in
private theorem finiteBase_frameKernel {F : Poly k n} (A : Matrix (Fin (6+4)) (Fin n) k)
    (M : NormalForms k 4 6) (onto : Function.Surjective A.mulVecLin)
    (eq : F=normalFramePolynomial A M.outputs M.residual) :
    M.hasModel F ∧ finrank k (frameNormalMap A).ker=n-4 ∧
      ((frameNormalMap A).ker : Set _) ⊆ singularCone F := by
  let E := splitEndpointCoordinates k 6 4
  let L := E.toLinearMap.comp A.mulVecLin
  have sur : Function.Surjective L := E.surjective.comp onto
  have values (x) : eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual := by
    rw [eq,normalFramePolynomial_eval]
    rfl
  have normal (x) : frameNormalMap A x=(L x).2 := rfl
  have surN : Function.Surjective (frameNormalMap A) := fun t ↦ by
    obtain ⟨x,hx⟩ := sur (0,t)
    exact ⟨x,(normal x).trans (congrArg Prod.snd hx)⟩
  have rk := (frameNormalMap A).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surN,finrank_top,finrank_fin_fun,finrank_fin_fun] at rk
  exact ⟨⟨L,sur,values⟩,by omega,fun x hx ↦ M.singular_of_normalZero L values x hx⟩

/-- For a fixed cubic and two lists of pivot columns, the normalized
matrix and all coefficients vary in a finite set over the algebraic
closure. Distinct admissible free planes may occur. -/
theorem finiteBaseSix_chartData_finite (F : Poly k n) (u : Fin 4 → Fin n) (v : Fin 6 → Fin n) :
    {z : Matrix (Fin (6+4)) (Fin n) k × (Fin 6 → Poly k 4) × Poly k 4 |
      normalFramePivot z.1 u v ∧ Function.Surjective z.1.mulVecLin ∧
      F=normalFramePolynomial z.1 z.2.1 z.2.2 ∧ ∃ M : NormalForms k 4 6,
        (∀ i,M.outputs i=z.2.1 i) ∧ M.residual=z.2.2 ∧ M.base.Finite ∧ M.genericallyFinite}.Finite := by
  let S := {z : Matrix (Fin (6+4)) (Fin n) k × (Fin 6 → Poly k 4) × Poly k 4 |
    normalFramePivot z.1 u v ∧ Function.Surjective z.1.mulVecLin ∧
    F=normalFramePolynomial z.1 z.2.1 z.2.2 ∧ ∃ M : NormalForms k 4 6,
      (∀ i,M.outputs i=z.2.1 i) ∧ M.residual=z.2.2 ∧ M.base.Finite ∧ M.genericallyFinite}
  change S.Finite
  rcases S.eq_empty_or_nonempty with empty | ⟨z,hz⟩
  · rw [empty]
    exact Set.finite_empty
  obtain ⟨_,onto,eq,M,out,res,base,gen⟩ := hz
  have rep := finiteBase_frameKernel (F:=F) z.1 M onto (by rw [funext out,res]; exact eq)
  have rank := LinearMap.finrank_le_finrank_of_surjective (f:=z.1.mulVecLin) onto
  simp only [finrank_fin_fun] at rank
  have finite := (M.finiteBase_singularPlanes rep.1 gen base (by omega)).2
  apply finite.of_injOn (f:=fun a ↦ (frameNormalMap a.1).ker)
  · rintro a ⟨_,sa,ea,H,hq,hg,_,_⟩
    exact (finiteBase_frameKernel (F:=F) a.1 H sa (by rw [funext hq,hg]; exact ea)).2
  · rintro a ⟨pa,_,ea,H,hq,_,_,_⟩ b ⟨pb,_,eb,_⟩ same
    have ind : LinearIndependent k a.2.1 := (funext hq) ▸ H.independent
    obtain ⟨ha,ho,hr⟩ := normalFramePivot_unique a.1 b.1 u v pa pb _ _ _ _ ind same (ea.symm.trans eb)
    exact Prod.ext ha (Prod.ext ho hr)

end DimensionGrowth
