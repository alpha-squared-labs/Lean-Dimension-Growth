/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavyPartialBlocks
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryQuadricContractedLine
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The output systems of the twelve-coordinate reduction in their actual
ground-field coordinates. The ternary output is represented by four
independent ternary quadrics before forming its projective map. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- At a singular point of the complete binary block both of its original
light coordinates vanish. -/
theorem nineBinaryHeavyPartials_singularBase {k : Type} [Field k] {G : Poly k 9}
    {σ : Equiv.Perm (Fin 9)} (binary : nineBinaryHeavyPartials G σ)
    (x : Vec k 9) (sing : x∈singularCone G) : x (σ 0)=0 ∧ x (σ 1)=0 := by
  let E := (aeval (R:=k) x).toLinearMap
  have incl : Submodule.span k (Set.range (binaryQuadraticBasis k (σ 0) (σ 1))) ≤ E.ker := by
    rw [← (show Submodule.span k (Set.range (fun i : Fin 3 ↦ pderiv (σ (Fin.natAdd 6 i)) G))=_ from binary)]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact sing.2 _
  have square (j : Fin 9) : monomial (quadraticMonomialIndex j j) (1:k)=(X j : Poly k 9)*X j := by
    change monomial _ (1:k)=monomial (Finsupp.single j 1) (1:k)*monomial (Finsupp.single j 1) 1
    rw [monomial_mul_monomial,one_mul]
  have vanish (i : Fin 3) : eval x (binaryQuadraticBasis k (σ 0) (σ 1) i)=0 :=
    incl (Submodule.subset_span (Set.mem_range_self i))
  have first := vanish 0
  have second := vanish 2
  change eval x (monomial (quadraticMonomialIndex (σ 0) (σ 0)) (1:k))=0 at first
  change eval x (monomial (quadraticMonomialIndex (σ 1) (σ 1)) (1:k))=0 at second
  rw [square,map_mul,eval_X] at first second
  exact ⟨mul_self_eq_zero.mp first,mul_self_eq_zero.mp second⟩

/-- Descend the four high partials to actual ternary quadratic equations
over the original field. Independence survives and evaluation commutes
with the original choice of light coordinates. -/
theorem nineTernaryHeavyPartials_output {k : Type} [Field k] {G : Poly k 9}
    (hom : G.IsHomogeneous 3) {σ : Equiv.Perm (Fin 9)} (system : nineTernaryHeavyPartials G σ) :
    ∃ Q : Fin 4 → Poly k 3, LinearIndependent k Q ∧ (∀ i,(Q i).IsHomogeneous 2) ∧
      (∀ i, rename (fun j : Fin 3 ↦ σ (j.castAdd 6)) (Q i)=pderiv (σ (Fin.natAdd 5 i)) G) ∧
      ∀ (i : Fin 4) (x : Vec k 9), eval (fun j : Fin 3 ↦ x (σ (j.castAdd 6))) (Q i)=
        eval x (pderiv (σ (Fin.natAdd 5 i)) G) := by
  classical
  let f (j : Fin 3) : Fin 9 := σ (j.castAdd 6)
  let P (i : Fin 4) := pderiv (σ (Fin.natAdd 5 i)) G
  obtain ⟨ind,support⟩ := system
  have inj : Function.Injective f := σ.injective.comp (Fin.castAdd_injective 3 6)
  have desc (i : Fin 4) : ∃ q : Poly k 3, rename f q=P i := by
    apply exists_rename_eq_of_vars_subset_range (P i) f inj
    intro j hj
    obtain ⟨a,ha,member⟩ := (mem_vars_iff_mem_support j).mp hj
    obtain ⟨s,t,eq⟩ := support i a ha
    by_contra out
    have miss (l : Fin 3) : j≠f l := fun e ↦ out ⟨l,e.symm⟩
    apply Finsupp.mem_support_iff.mp member
    change a j=0
    rw [eq]
    change ((Finsupp.single (f s) 1 + Finsupp.single (f t) 1 : Fin 9 →₀ ℕ) j)=0
    simp [Ne.symm (miss s),Ne.symm (miss t)]
  choose Q eq using desc
  let L := (rename (R:=k) f).toLinearMap
  have family : L ∘ Q=P := funext eq
  have independent : LinearIndependent k (L ∘ Q) := family ▸ ind
  refine ⟨Q,independent.of_comp L,fun i ↦ (IsHomogeneous.rename_isHomogeneous_iff inj).mp ?_,eq,?_⟩
  · rw [eq]
    exact hom.pderiv
  · intro i x
    exact (eval_rename f x (Q i)).symm.trans (congrArg (eval x) (eq i))

end DimensionGrowth
