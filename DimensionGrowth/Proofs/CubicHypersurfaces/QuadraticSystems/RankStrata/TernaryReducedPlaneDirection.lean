/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.TernaryReducedTransversePlane
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.TernaryReducedTransversePlane

/-! Every ground plane contains a nonzero direction where a reduced
ternary cubic or one of its first directional derivatives is nonzero. -/
public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k]

theorem ternaryReduced_planeDirection {P : Poly k 3} (hom : P.IsHomogeneous 3)
    (sq : Squarefree (geometric P)) (large : 3<ringChar k) (size : 6<Fintype.card k)
    (ℓ : Dual k (Vec k 3)) : ∃ v : Vec k 3,v≠0 ∧ ℓ v=0 ∧
        (eval v P≠0 ∨ ∃ u : Vec k 3,eval v (polar P u)≠0) := by
  obtain ⟨w,t,_,transverse⟩ := finitePencilLine hom (mvSquarefree_of_map _ sq) large size
  let J := cubicPencilMap w t
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
    (f:=ℓ.comp J) (by rw [finrank_self,finrank_fin_fun];decide))
  have nz : J x≠0 := by
    intro z
    have x0 : x 0=0 := congrFun z 2
    have x1 : x 1=0 := by simpa [J,cubicPencilMap,x0] using congrFun z 0
    exact nx (funext fun i ↦ by fin_cases i <;> assumption)
  refine ⟨J x,nz,hx,or_iff_not_imp_left.mpr fun h ↦ ⟨cubicPencilCentre w,transverse x nx (not_ne_iff.mp h)⟩⟩

end DimensionGrowth
