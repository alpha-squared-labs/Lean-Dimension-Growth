/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimensionStrata
public import DimensionGrowth.Statements.Local
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarKernelPairs
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

/-! In `Claim.topDegreeTwists` a parameter is exceptional if some scalar level has the
full fibre dimension. This locus can be constructed directly from the
given phase graph, before choosing any cohomological realization. -/

@[expose] public noncomputable section
open scoped Classical
open MvPolynomial
namespace DimensionGrowth

def phaseLevelParameters {k : Type} [Field k] {r n : ℕ} (A : Phase k r n) (e : ℕ) :
    Set (Vec (Alg k) r) :=
  {z | ∃ c : Alg k, affineDim {x | x∈A.domain z ∧ A.value z x=c}=e}

/-- Only the complexity of the value graph is required to bound the
locus of full-dimensional levels, including for a geometric phase. -/
theorem phaseLevelParameters_of_graph (r n b e : ℕ) :
    ∃ d, ∀ (k : Type) [Field k] (A : Phase k r n),
      complexity (functionGraph (joint A.domain) (fun u ↦ A.value (front u) (back u))) b →
      complexity (phaseLevelParameters A e) d := by
  let pick : Fin ((r+n)+1) → Fin ((r+1)+n) := Fin.addCases
    (Fin.addCases (fun i ↦ (i.castAdd 1).castAdd n) (Fin.natAdd (r+1))) (fun _ ↦ (Fin.last r).castAdd n)
  obtain ⟨d,levelDim⟩ := fibreDimensionStratum_complexity (r+1) n (((r+1)+n)+b) e
  obtain ⟨t,proj⟩ := nonemptyFibre_complexity r 1 d
  refine ⟨t,?_⟩
  intro k _ A bounded
  let G := functionGraph (joint A.domain) (fun u ↦ A.value (front u) (back u))
  let W := {u : Vec (Alg k) ((r+1)+n) | u ∘ pick ∈ G}
  have graph : complexity W (((r+1)+n)+b) := bounded.pullCoordinates pick
  let T := {v : Vec (Alg k) (r+1) | let Z := {x | Fin.append v x∈W}; Z.Nonempty ∧ affineDim Z=e}
  have tests : complexity T d := levelDim (Alg k) W graph
  have projected := proj (Alg k) T tests
  have read (z : Vec (Alg k) r) (c : Vec (Alg k) 1) (x : Vec (Alg k) n) :
      Fin.append (Fin.append z c) x ∘ pick = Fin.append (Fin.append z x) c := by
    funext i
    cases i using Fin.addCases with
    | left i => cases i using Fin.addCases <;> simp [pick,-Fin.natAdd_eq_addNat]
    | right i =>
      have eq : i=0 := Subsingleton.elim ..
      subst i
      simp only [Function.comp_apply,pick,Fin.addCases_right,Fin.append_left,Fin.append_right]
      exact Fin.append_right z c (0 : Fin 1)
  have fibre (z : Vec (Alg k) r) (c : Vec (Alg k) 1) :
      {x | Fin.append (Fin.append z c) x∈W}={x | x∈A.domain z ∧ A.value z x=c 0} := by
    ext x
    change (Fin.append (Fin.append z c) x ∘ pick∈G) ↔ _
    rw [read]
    change ((fun i ↦ Fin.append (Fin.append z x) c ((i.natAdd r).castAdd 1)) ∈
      A.domain (fun i ↦ Fin.append (Fin.append z x) c ((i.castAdd n).castAdd 1)) ∧
      Fin.append (Fin.append z x) c ((0 : Fin 1).natAdd (r+n)) =
        A.value (fun i ↦ Fin.append (Fin.append z x) c ((i.castAdd n).castAdd 1))
                (fun i ↦ Fin.append (Fin.append z x) c ((i.natAdd r).castAdd 1))) ↔ _
    simp only [Fin.append_left,Fin.append_right,Set.mem_ofPred_eq]
    exact and_congr_right fun _ ↦ eq_comm
  have ne {S : Set (Vec (Alg k) n)} (dim : affineDim S=e) : S.Nonempty := by
    by_contra! empty
    rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at dim
    exact WithBot.bot_ne_coe dim
  convert projected using 1
  ext z
  constructor
  · rintro ⟨c,h⟩
    refine ⟨fun _ ↦ c,?_⟩
    change {x | Fin.append (Fin.append z (fun _ : Fin 1 ↦ c)) x ∈ W}.Nonempty ∧ _
    simpa only [fibre] using And.intro (ne h) h
  · rintro ⟨c,h⟩
    refine ⟨c 0,?_⟩
    change _ ∧ affineDim {x | Fin.append (Fin.append z c) x ∈ W}=e at h
    simpa only [fibre] using h.2

private theorem phaseLevelParameters_fixed (r n b e : ℕ) :
    ∃ d, ∀ (k : Type) [Field k] (A : Phase k r n), A.bounded b → complexity (phaseLevelParameters A e) d := by
  obtain ⟨d,bound⟩ := phaseLevelParameters_of_graph r n b e
  exact ⟨d,fun k _ A size ↦ bound k A size.2.1⟩

/-- Uniform complexity of the exceptional locus in all original parameters.
The constant is chosen before the field, arities, dimension and phase. -/
theorem phaseLevelParameters_complexity (b : ℕ) :
    ∃ d, ∀ (k : Type) [Field k] (r n : ℕ) (A : Phase k r n), A.bounded b →
      ∀ e, complexity (phaseLevelParameters A e) d := by
  choose d bound using fun r n e ↦ phaseLevelParameters_fixed r n b e
  let L := Finset.range (b+1)
  let U := L.sup (fun r ↦ L.sup (fun n ↦ L.sup (d r n)))
  refine ⟨max b U,?_⟩
  intro k _ r n A h e
  have rn := h.1.1
  by_cases le : e≤n
  · have take {i} (h : i≤b) : i∈L := Finset.mem_range.mpr (by omega)
    exact (bound r n e k A h).enlarge ((((Finset.le_sup (f:=d r n) (take (by omega : e≤b))).trans
      (Finset.le_sup (f:=fun j ↦ L.sup (d r j)) (take (by omega : n≤b)))).trans
      (Finset.le_sup (f:=fun i ↦ L.sup (fun j ↦ L.sup (d i j))) (take (by omega : r≤b)))).trans (le_max_right ..))
  · have empty : phaseLevelParameters A e=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨c,level⟩
      have upper := (affineDim_mono (Set.subset_univ {x | x∈A.domain z ∧ A.value z x=c})).trans_eq (affineDim_univ n)
      rw [level] at upper
      exact le (by exact_mod_cast upper)
    rw [empty]
    exact ⟨(by omega : r≤b).trans (le_max_left ..),[],by simp,by simp,by simp⟩

end DimensionGrowth
