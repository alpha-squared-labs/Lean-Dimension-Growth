/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularLinearSpaceSpecialization
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A ground singular linear space of a uniform cubic extends over
the algebraic closure once the residue cardinality is at least three. -/
public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

theorem cubicGroundSingularSpace_geometric {k : Type} [Field k] [Fintype k] {n m : ℕ}
    (large : 3≤Fintype.card k) (F : Poly k n) (hom : F.IsHomogeneous 3) (U : Submodule k (Vec k n)) (width : finrank k U=m)
    (sing : (U : Set _)⊆singularCone F) : hasSingularLinearSpace (geometric F) m := by
  let b := Module.finBasis k U
  let L := frameEmbedding b
  let η := algebraMap k (Alg k)
  let A := L.toMatrix'.map η
  have ext {d : ℕ} {P : Poly k n} (deg : P.IsHomogeneous d) (small : d≤3) (on : ∀ z∈U,eval z P=0) (x) (hx : x∈baseSpace U) :
      eval x (geometric P)=0 := by
    have zero : linearPullback L P=0 := (homogeneous_linearPullback L deg).eq_zero_of_forall_eval_eq_zero_of_le_card
      (fun y ↦ (eval_linearPullback L y P).trans (on _ (b.equivFun.symm y).property))
      (by rw [Cardinal.mk_fintype];exact_mod_cast small.trans large)
    have pull : linearPullback A.mulVecLin (geometric P)=0 := (linearPullback_baseChange η L P).symm.trans (by rw [zero,map_zero])
    obtain ⟨z,rfl⟩ := (frameEmbedding_baseChange b).2.ge hx
    exact (eval_linearPullback A.mulVecLin z (geometric P)).symm.trans (by rw [pull,map_zero])
  refine ⟨baseSpace U,(baseSpace_finrank U).trans width,?_⟩
  intro x hx
  refine ⟨ext hom le_rfl (fun z hz ↦ (sing hz).1) x hx,?_⟩
  intro i
  change eval x (pderiv i (map η F))=0
  rw [pderiv_map]
  exact ext (show (pderiv i F).IsHomogeneous 2 from hom.pderiv) (by decide) (fun z hz ↦ (sing hz).2 i) x hx

end DimensionGrowth
