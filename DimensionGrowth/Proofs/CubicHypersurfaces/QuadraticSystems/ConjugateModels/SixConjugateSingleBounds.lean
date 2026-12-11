/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.SixConjugateNormalLine
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineQuotientFibres
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The six-output single transform on a ground-field endpoint mask
excluding all zero outputs. The estimate is uniform in splitting type. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem singleEndpoint_nonzeroSixIncidence {k : Type} [Field k] [NeZero (2:Alg k)] {b : ℕ}
    (E : Endpoint k 10 6 4) (indep : LinearIndependent (Alg k) E.H) (cx : complexity E.openSet b)
    (nz : ∀ z∈E.normalOpen,(fun j ↦ eval z (E.H j))≠0) (v : Vec (Alg k) 6) :
    dimAtMost (singleEndpointIncidence E v) 2 := by
  let M := endpointNormalForms E indep
  rcases M.base.finite_or_infinite with finite|inf
  · exact singleEndpointIncidence_finiteBase E indep finite cx v
  obtain ⟨B,bounded⟩ := singleEndpointIncidence_complexity 10 6 4 b
  apply incidence_dimension_over_tail (d:=1) (e:=1) _ ⟨B,bounded k E cx v⟩ Set.univ
    (Or.inr ⟨1,affineDim_univ 1,le_rfl⟩) (fun _ _ ↦ Set.mem_univ _)
  intro a
  let y (i : Fin 6) := -v i/(a 0)
  let Z := {u | u∈E.normalOpen ∧ M.mapValue u=y}
  have dim : dimAtMost Z 1 := by
    by_cases zero : y=0
    · left
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun x hx ↦ nz x hx.1 (hx.2.trans zero)
    exact dimAtMost_subset (fun _ hx ↦ hx.2) (sixQuaternary_infiniteBase_nonzeroFibre M inf y zero)
  apply dimAtMost_subset _ dim
  intro u hu
  have head : front (Fin.append u a)=u := funext (Fin.append_left u a)
  have last : Fin.append u a (Fin.last 4)=a 0 := Fin.append_right u a 0
  obtain ⟨ne,mem,eq⟩ := hu
  rw [last] at ne
  rw [head] at mem
  rw [head,last] at eq
  exact ⟨mem,funext fun i ↦ (eq_div_iff ne).mpr ((mul_comm ..).trans (eq i))⟩

/-- Any six-output endpoint on a bounded mask excluding the zero output
has the q^7 single-transform bound, over the actual odd finite field.
This applies when the original geometric pair stays nonsplit and when
it splits at a selected prime. -/
theorem sixQuaternary_nonzeroMask_single (b : ℕ) :
    ∃ (C : ℝ) (b' : ℕ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],ringChar k≠2 →
      ∀ E : Endpoint k 10 6 4,LinearIndependent (Alg k) E.H → complexity E.openSet b →
      (∀ z∈E.normalOpen,(fun j ↦ eval z (E.H j))≠0) → ∀ ψ : AddChar k ℂ,ψ≠1 →
      ∃ S : Set (Vec (Alg k) 10),complexity S b' ∧ codimAtLeast S 2 ∧
        ∀ l,‖E.original ψ 0 l false‖≤C*residueSize k^7 ∧ (¬geomGrid S l → E.original ψ 0 l false=0) := by
  obtain ⟨C,b',bound⟩ := fourNormalSingle_of_twoGeneratingConjugates 6 b
  refine ⟨max 1 C,b',zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro k _ _ odd E indep cx nonzero ψ nt
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  obtain ⟨v,line⟩ := sixQuaternary_conjugateNormalLine E indep (NeZero.ne _)
  have generated := endpointConjugates_of_commonNormalLine E v (fun τ x hx ↦ line τ ⟨x,hx,rfl⟩)
  obtain ⟨S,complex,cod,all⟩ := bound k E ψ nt odd cx (singleEndpoint_nonzeroSixIncidence E indep cx nonzero) generated
  refine ⟨S,complex,cod,fun l ↦ ⟨(all l).1.trans ?_,(all l).2⟩⟩
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (Nat.cast_nonneg (Fintype.card k)) _)

end DimensionGrowth
