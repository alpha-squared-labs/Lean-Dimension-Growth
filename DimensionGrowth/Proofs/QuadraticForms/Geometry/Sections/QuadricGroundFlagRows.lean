/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagBlockFrame
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricRadicalLocalRows
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldQuadricContact
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.EffectiveCoordinateSection
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! The original high transverse rank rows follow from the normal flag
itself over the residue field, with no separate block model or binary
rank certificate. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem blockOutput_positive {k : Type} [Field k] [NeZero (2:k)] {N R : ℕ}
    {F : Poly k (N+3)} (hom : F.IsHomogeneous 3) {A S H : Submodule k (Vec k (N+3))}
    (flag : normalFlag F A S H R) (pos : ∃ d∈S, ∃ v∈H, eval v (polar F d)≠0)
    (E : Vec k (N+3) ≃ₗ[k] (Vec k N × Vec k 3)) (B : Fin N → Poly k 3)
    (span : ∀ v,v∈S ↔ (E v).2=0) (hyper : ∀ v,v∈H ↔ (E v).2 0=0)
    (output : ∀ x t, eval (E.symm (0,t)) (polar F (E.symm (x,0))) = x ⬝ᵥ quadricZeroCentreOutputs B t) :
    0<finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) := by
  classical
  obtain ⟨d,ds,v,vh,nz⟩ := pos
  let _ : Module.Finite k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) :=
    Module.Finite.span_of_finite k (Set.finite_range _)
  by_contra! low
  have zero := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero low)
  have vanish (i) : quadricZeroCentreRestriction B i=0 :=
    (show quadricZeroCentreRestriction B i∈(⊥ : Submodule k (Poly k 2)) from
      zero ▸ Submodule.subset_span (Set.mem_range_self i))
  let x := (E d).1
  let a := (E v).1
  let t := (E v).2
  let p := E.symm (0,t)
  let s := E.symm (a,0)
  have rep : p+s=v := by apply E.injective; simp [p,s,a,t]
  have rs : s∈S := (span s).mpr (by simp [s])
  have ph : p∈H := (hyper p).mpr (by simpa [p,t] using (hyper v).mp vh)
  have dir : E.symm (x,0)=d := by
    apply E.injective
    rw [E.apply_symm_apply]
    exact Prod.ext rfl ((span d).mp ds).symm
  have tailEq : flagTailLift (Fin.tail t)=t := by
    funext i
    cases i using Fin.cases with
    | zero => exact ((hyper v).mp vh).symm
    | succ j => rfl
  have all : quadricZeroCentreOutputs B t=0 := by
    funext i
    change eval t (B i)=0
    rw [←tailEq,←eval_linearPullback,show linearPullback flagTailLift (B i)=0 from vanish i,map_zero]
  apply nz
  rw [←rep,normalFlag_sectionPolar_translation_of_odd hom flag ds rs ph,←dir,output,all,dotProduct_zero]

/-- After an arbitrary change of basis, the two-centre estimate on the
descended hyperplane complement holds for a positive ground-field flag.
At least nineteen effective variables suffice without an additional rank test. -/
theorem quadricGroundFlag_fixedRows (N : ℕ) (large : 7≤N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)], 3<Fintype.card k →
      ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (A S H : Submodule k (Vec k (N+3))) (R : ℕ), normalFlag F A S H R → finrank k S=N →
      (N+19≤3*R ∨ R<N ∧ N+13≤3*R ∨ 16≤N) →
      (∃ d∈S, ∃ x∈H, eval x (polar F d)≠0) → Claim.quadraticAndScalarSums →
      let O := {x : Vec (Alg k) (N+3) | x ∉ baseSpace H}
      admissibleOpen (baseSpace H) O b ∧ ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) 34 b := by
  classical
  obtain ⟨b,row⟩ := quadricRadical_fixed_localRows_pullback N (N+3) large
  refine ⟨b,?_⟩
  intro k _ _ _ _ size F hom full A S H R flag width high positive gauss
  obtain ⟨E,M,B,C,sym,rank,bh,_,span,hyper,model,output⟩ := normalFlag_quadricBlockFrame hom flag width
  let L := E.trans (splitEndpointCoordinates k N 3).symm
  let G := linearPullback L.symm.toLinearMap F
  have cub : G.IsHomogeneous 3 := homogeneous_linearPullback _ hom
  have equation : F=linearPullback L.toLinearMap G := by
    rw [show G=_ from rfl,←linearPullback_comp_apply,
      show L.symm.toLinearMap.comp L.toLinearMap=LinearMap.id from LinearMap.ext L.symm_apply_apply]
    have axis (i : Fin (N+3)) : linearPullback (LinearMap.id : Vec k (N+3) →ₗ[k] _) (X i)=X i := by
      simp [linearPullback,linForm,LinearMap.toMatrix'_apply,Pi.single_apply,ite_mul]
    have idPoly (P : Poly k (N+3)) : linearPullback (LinearMap.id : Vec k (N+3) →ₗ[k] _) P=P := by
      induction P using MvPolynomial.induction_on with
      | C a => simp [linearPullback]
      | add f g hf hg => rw [map_add,hf,hg]
      | mul_X f i hf => rw [map_mul,hf,axis]
    exact (idPoly F).symm
  have eff := le_antisymm (effective_le_variables G) (full.symm.le.trans (equation ▸ effective_pullback_le_effective L.toLinearMap G))
  have standard (x t) : eval (Fin.append x t) G=quadricZeroCentreModel M B (fun u ↦ eval u C) x t := by
    rw [show G=_ from rfl,eval_linearPullback]
    have inv : L.symm (Fin.append x t)=E.symm (x,t) := by
      change E.symm ((splitEndpointCoordinates k N 3) ((splitEndpointCoordinates k N 3).symm (x,t)))=_
      rw [LinearEquiv.apply_symm_apply]
    exact inv ▸ model x t
  have rankTest : N+19≤3*M.rank ∨ M.rank<N ∧ N+13≤3*M.rank := by
    have nullity := (quadricCentre_radical_le_six M B bh
      (quadricZeroCentre_tangentEssential_of_effective size G cub eff M sym B _ standard)).2
    omega
  have hh : (coordinateHyperplane k ((0:Fin 3).natAdd N)).comap L.toLinearMap=H := by
    ext v
    change (Fin.append (E v).1 (E v).2) ((0:Fin 3).natAdd N)=0 ↔ _
    rw [Fin.append_right]
    exact (hyper v).symm
  have table := row k size G cub eff M sym rankTest B bh (blockOutput_positive hom flag positive E B span hyper output)
    (Or.inr gauss) _ standard L.toLinearMap L.surjective
  dsimp only at table
  rwa [hh,←equation] at table

end DimensionGrowth
