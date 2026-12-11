/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinaryWidths
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.FourOutputBinaryCoordinates
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The binary quadratic map in the actual light coordinates of the
nine-coordinate quotient. Its three independent components give a
projective embedding of the binary directions. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- The three largest partials descend to a basis of the binary quadrics
over the ground field, compatibly with evaluation in the original frame. -/
theorem nineBinaryHeavyPartials_output {k : Type} [Field k] {G : Poly k 9}
    (hom : G.IsHomogeneous 3) (rank : effective G=9) {σ : Equiv.Perm (Fin 9)}
    (binary : nineBinaryHeavyPartials G σ) :
    ∃ Q : Fin 3 → Poly k 2, LinearIndependent k Q ∧ (∀ i,(Q i).IsHomogeneous 2) ∧
      (∀ i,rename (fun j : Fin 2 ↦ σ (j.castAdd 7)) (Q i)=pderiv (σ (Fin.natAdd 6 i)) G) ∧
      ∀ (i : Fin 3) (x : Vec k 9),eval (fun j : Fin 2 ↦ x (σ (j.castAdd 7))) (Q i)=
        eval x (pderiv (σ (Fin.natAdd 6 i)) G) := by
  let f (j : Fin 2) := σ (j.castAdd 7)
  let t (i : Fin 3) := σ (Fin.natAdd 6 i)
  let P (i : Fin 3) := pderiv (t i) G
  let L := (rename (R:=k) f).toLinearMap
  have basisIn (i : Fin 3) : binaryQuadraticBasis k (σ 0) (σ 1) i ∈ L.range := by
    have prod (j l : Fin 2) : monomial (quadraticMonomialIndex (f j) (f l)) (1:k) ∈ L.range := by
      refine ⟨X j*X l,?_⟩
      change rename f ((X j : Poly k 2)*X l)=_
      rw [map_mul,rename_X,rename_X,X,X,monomial_mul_monomial,one_mul]
    fin_cases i
    · exact prod 0 0
    · exact prod 0 1
    · exact prod 1 1
  have incl : Submodule.span k (Set.range P)≤L.range := by
    change Submodule.span k (Set.range P)=_ at binary
    rw [binary]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact basisIn i)
  have desc (i : Fin 3) : ∃ q : Poly k 2,rename f q=P i := incl (Submodule.subset_span (Set.mem_range_self i))
  choose Q eq using desc
  have all : LinearIndependent k (fun i ↦ pderiv i G) := linearIndependent_iff_card_eq_finrank_span.mpr
    (by simpa only [Fintype.card_fin,Set.finrank,effective] using rank.symm)
  have ind : LinearIndependent k P := all.comp t (σ.injective.comp (Fin.natAdd_injective 3 6))
  have img : L ∘ Q=P := funext eq
  have independent : LinearIndependent k (L ∘ Q) := img ▸ ind
  have inj : Function.Injective f := σ.injective.comp (Fin.castAdd_injective 2 7)
  refine ⟨Q,independent.of_comp L,fun i ↦ (IsHomogeneous.rename_isHomogeneous_iff inj).mp ?_,eq,?_⟩
  · rw [eq]
    exact hom.pderiv
  · intro i x
    exact (eval_rename f x (Q i)).symm.trans (congrArg (eval x) (eq i))

end DimensionGrowth
