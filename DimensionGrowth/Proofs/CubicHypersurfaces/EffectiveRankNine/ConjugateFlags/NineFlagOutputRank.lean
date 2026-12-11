/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricResidueFlagDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldQuadricContact
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputSingularSpan
import all DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexReductionMatrix

/-! The binary output rank of a descended flag is measured on the original
section vertex, over its finite field. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem flagBlock_binaryRank_add_vertex {k : Type} [Field k] [NeZero (2:k)]
    {N R : ℕ} {F : Poly k (N+3)} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k (N+3))} (flag : normalFlag F A S H R)
    (E : Vec k (N+3) ≃ₗ[k] (Vec k N × Vec k 3)) (B : Fin N → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (span : ∀ v,v∈S ↔ (E v).2=0)
    (hyper : ∀ v,v∈H ↔ (E v).2 0=0)
    (output : ∀ x t,eval (E.symm (0,t)) (polar F (E.symm (x,0)))=x ⬝ᵥ quadricZeroCentreOutputs B t) :
    finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B)))+
      finrank k (S ⊓ sectionVertexSpace F H : Submodule k (Vec k (N+3)))=N := by
  classical
  let P := Fintype.linearCombination k (quadricZeroCentreRestriction B)
  let J := E.symm.toLinearMap.comp (LinearMap.inl k (Vec k N) (Vec k 3))
  have js (x) : J x∈S := (span _).mpr (by simp [J])
  have liftH (t : Vec k 2) : E.symm (0,flagTailLift t)∈H := (hyper _).mpr (by simp [flagTailLift])
  have val (x : Vec k N) (t : Vec k 2) : eval t (P x)=
      x ⬝ᵥ quadricZeroCentreOutputs B (flagTailLift t) := by
    simp [P,Fintype.linearCombination_apply,quadricZeroCentreRestriction,quadricZeroCentreOutputs,
      smul_eq_C_mul,eval_linearPullback,dotProduct]
  have equal : P.ker.map J=S ⊓ sectionVertexSpace F H := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨js _,flag.2.1 (js _),?_⟩
      intro z hz
      let a := (E z).1
      let t := (E z).2
      let u := Fin.tail t
      have tail : flagTailLift u=t := by
        funext i
        cases i using Fin.cases with
        | zero => exact ((hyper _).mp hz).symm
        | succ i => rfl
      have rep : E.symm (0,flagTailLift u)+J a=z := by
        apply E.injective
        simp [J,a,tail,t]
      have hz' : P x=0 := hx
      rw [←rep,normalFlag_sectionPolar_translation_of_odd hom flag (js _) (js _) (liftH _)]
      change eval _ (polar F (E.symm (x,0)))=0
      rw [output,←val,hz',map_zero]
    · rintro ⟨hs,hv⟩
      let x := (E v).1
      have rep : J x=v := by
        apply E.injective
        change E (E.symm (x,0))=_
        rw [E.apply_symm_apply]
        exact Prod.ext rfl ((span _).mp hs).symm
      refine ⟨x,?_,rep⟩
      have quad : (P x).IsHomogeneous 2 := by
        change (∑ i,x i • quadricZeroCentreRestriction B i).IsHomogeneous 2
        exact (homogeneousSubmodule (Fin 2) k 2).sum_mem fun i _ ↦
          (homogeneousSubmodule (Fin 2) k 2).smul_mem _ (homogeneous_linearPullback flagTailLift (bh i))
      apply quadraticGrid_vanish _ quad.totalDegree_le
      intro i
      rw [val,←output]
      change eval _ (polar F (J x))=0
      rw [rep]
      exact hv.2 _ (liftH _)
  have inj : Function.Injective J := E.symm.injective.comp (fun _ _ h ↦ congrArg Prod.fst h)
  have dim := P.finrank_range_add_finrank_ker
  rw [←equal,←(Submodule.equivMapOfInjective J inj P.ker).finrank_eq,←Fintype.range_linearCombination]
  simpa only [P,finrank_fin_fun] using dim

end DimensionGrowth
