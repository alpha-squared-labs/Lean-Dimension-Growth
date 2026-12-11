/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImageInactive
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseQuadricImageTests
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantFrameTests

/-! Preserving the residual gradient and every output derivative at a
single common normal point on passage to the two original residue fields. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem activeNormalRadical_systemTests (f : ℕ) :
    NormalSystemTests 4 f (fun _ _ M ↦ M.activeOnNormalRadical) := by
  intro R _ Q G
  let J (ij : Fin f × Fin 4) := pderiv ij.2 (Q ij.1)
  let S := ((Finset.univ.image J)∪Finset.univ.image (fun j : Fin 4 ↦ pderiv j G))∪
    Finset.univ.image (fun j : Fin 4 ↦ (X j : Poly R 4))
  obtain ⟨U,points⟩ := polynomialFrame_specialization S
  refine ⟨U,?_⟩
  rintro k l _ _ _ _ φ ψ same M N old new oldG newG active
  change ∀ p,jacobian N.outputs p=0 → gradientAt N.residual p=0 → p=0
  intro p jac grad
  obtain ⟨q,keep⟩ := points l k ψ φ (fun c hc ↦ (same c hc).symm) p
  have compare (P : Poly R 4) (hp : P∈S) : eval p (map ψ P)=0 ↔ eval q (map φ P)=0 := by
    simpa only [eval_map] using keep P hp
  have oldJac : jacobian M.outputs q=0 := by
    ext i j
    change eval q (pderiv j (M.outputs i))=0
    have eq := compare (J (i,j)) (by simp [S])
    simp only [J,←pderiv_map,old,new] at eq
    exact eq.mp (congrFun (congrFun jac i) j)
  have oldGrad : gradientAt M.residual q=0 := by
    funext j
    have eq := compare (pderiv j G) (by simp [S])
    simp only [←pderiv_map,oldG,newG] at eq
    exact eq.mp (congrFun grad j)
  have zero := (show ∀ p,jacobian M.outputs p=0 → gradientAt M.residual p=0 → p=0 from active) q oldJac oldGrad
  funext j
  have eq := compare (X j) (by simp [S])
  simp only [map_X,eval_X] at eq
  exact eq.mpr (congrFun zero j)

namespace FiniteBaseQuadricRuling

@[expose] def activeCone {k : Type} [Field k] (M : NormalForms k 4 4) : Prop :=
  M.base.Finite ∧ M.hasBinarySquareOutputs ∧ M.activeOnNormalRadical

theorem activeCone_systemTests : NormalSystemTests 4 4 (fun _ _ ↦ activeCone) := by
  intro R _ Q G
  obtain ⟨U,cone⟩ := outputTests R Q
  obtain ⟨V,rad⟩ := activeNormalRadical_systemTests 4 R Q G
  refine ⟨U∪V,?_⟩
  rintro k l _ _ _ _ φ ψ same M N old new oldG newG ⟨finite,block,active⟩
  obtain ⟨a,b⟩ := cone k l φ ψ (fun c h ↦ same c (Finset.mem_union_left _ h)) M N old new ⟨finite,block⟩
  exact ⟨a,b,rad k l φ ψ (fun c h ↦ same c (Finset.mem_union_right _ h)) M N old new oldG newG active⟩

end FiniteBaseQuadricRuling
end DimensionGrowth
