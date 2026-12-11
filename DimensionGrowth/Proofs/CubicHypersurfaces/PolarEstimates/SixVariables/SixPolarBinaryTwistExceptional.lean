/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryTwistFamily
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimensionStrata

/-! In the twelve-dimensional base, exactly two-dimensional fibres
cost six conditions. Inside them the exceptional dual frequencies of
`Claim.topDegreeTwists` cost a further two conditions in the original eight twists. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k] (M : SixPolarBinaryModel k)

def surfaceBases : Set (Vec (Alg k) 12) :=
  {s | (M.binaryTwists.domain s).Nonempty ∧ affineDim (M.binaryTwists.domain s)=2}

def exceptionalTwists (E : Vec (Alg k) 12 → Set (Vec (Alg k) 8)) : Set (Vec (Alg k) 20) :=
  {s | back (m:=12) (n:=8) s∈E (front (m:=12) (n:=8) s) ∧ front (m:=12) (n:=8) s∈M.surfaceBases}

theorem surfaceBases_geometry :
    ∃ a,∀ (k : Type) [Field k] (M : SixPolarBinaryModel k),M.factor≠0 →
      complexity M.surfaceBases a ∧ codimAtLeast M.surfaceBases 6 := by
  obtain ⟨b,fam⟩ := binaryTwists_joint_complexity
  obtain ⟨a,strat⟩ := fibreDimensionStratum_complexity 12 5 b 2
  obtain ⟨_,regions⟩ := singularDomain_strata
  refine ⟨a,?_⟩
  intro k _ M active
  let K := Alg k
  obtain ⟨_,S,_,_,_,cs,cover⟩ := regions K M.geometricBinaryModel (M.geometricBinary_activity active)
  have sub : M.surfaceBases⊆S := by
    intro s
    induction s using joinedBase_induction with
    | all p v h w =>
      intro hs
      by_contra off
      have low := (cover p v h w).2.2 off
      have hd := (show _∧_ from hs).2
      change affineDim (M.binaryTwists.domain (joinedBase p v h w))=2 at hd
      rw [M.binaryTwists_domain] at hd
      have cap := affineDim_le_of_dimAtMost low
      rw [hd] at cap
      norm_num at cap
  have same (s : Vec K 12) : {x | Fin.append s x∈joint M.binaryTwists.domain}=M.binaryTwists.domain s := by
    ext x
    change back (Fin.append s x)∈M.binaryTwists.domain (front (Fin.append s x)) ↔ _
    rw [show front (Fin.append s x)=s from funext (Fin.append_left s x),
      show back (Fin.append s x)=x from funext (Fin.append_right s x)]
  have rank := strat K (joint M.binaryTwists.domain) (fam k M)
  simp only [same] at rank
  refine ⟨rank,?_⟩
  rcases cs with empty | ⟨cap,dim⟩
  · exact Or.inl (Set.subset_empty_iff.mp (empty ▸ sub))
  exact Or.inr ⟨cap,(affineDim_mono sub).trans dim⟩

theorem exceptionalTwists_geometry (b : ℕ) :
    ∃ d,∀ (k : Type) [Field k] (M : SixPolarBinaryModel k),M.factor≠0 →
      ∀ E : Vec (Alg k) 12 → Set (Vec (Alg k) 8),complexity (joint E) b →
        (∀ s,affineDim (M.binaryTwists.domain s)=2 → codimAtLeast (E s) 2) →
        complexity (M.exceptionalTwists E) d ∧ codimAtLeast (M.exceptionalTwists E) 8 := by
  obtain ⟨a,geometry⟩ := surfaceBases_geometry
  refine ⟨b+(20+a)+b*(20+a),?_⟩
  intro k _ M active E cx cod
  let K := Alg k
  obtain ⟨bounds,dim⟩ := geometry k M active
  let L := LinearMap.funLeft K K (Fin.castAdd 8 : Fin 12 → Fin 20)
  have size : complexity (M.exceptionalTwists E) _ := cx.inter (complexity_linearPullback L bounds)
  have small : dimAtMost M.surfaceBases 6 := by
    rcases dim with empty | ⟨_,cap⟩
    · exact Or.inl empty
    exact dimAtMost_of_affineDim_le _ cap
  refine ⟨size,Or.inr ⟨by decide,affineDim_le_of_dimAtMost ?_⟩⟩
  apply incidence_dimension_over_head (m:=12) (n:=8) (a:=6) (d:=6) (M.exceptionalTwists E) size M.surfaceBases small (fun _ hz ↦ hz.2)
  intro s
  by_cases on : s∈M.surfaceBases
  · apply dimAtMost_subset (T:=E s)
    · intro u hu
      have off := hu.1
      change back (Fin.append s u)∈E (front (Fin.append s u)) at off
      rwa [show back (Fin.append s u)=u from funext (Fin.append_right s u),
        show front (Fin.append s u)=s from funext (Fin.append_left s u)] at off
    rcases cod s on.2 with empty | ⟨_,cap⟩
    · exact Or.inl empty
    exact dimAtMost_of_affineDim_le _ cap
  exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr (fun u hu ↦ on
    ((show front (Fin.append s u)=s from funext (Fin.append_left s u)) ▸ hu.2)))

end DimensionGrowth.SixPolarBinaryModel
