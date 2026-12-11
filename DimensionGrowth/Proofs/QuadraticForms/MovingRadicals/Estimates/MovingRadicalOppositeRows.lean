/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalHessianCosts
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalResiduePresentation
import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows
import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanWeilBound
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.ResidueCubicQuotient
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilEffectivePresentation

/-! The unmasked opposite-scalar table from the count for pencils with moving radicals in arbitrary
original coordinates. The zero slice in the full-effective space lifts
to precisely the original vertex displacements. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.MovingRadical

/-- The fifth-scale opposite table, with original frequencies, all
endpoint values and every nonvertex original displacement. -/
theorem originalOppositeRows (n N : ℕ) (seven : 7≤N) :
    ∃ b : ℕ,∀ (k : Type) [Field k] [Fintype k] (F : Poly k n) (ψ : AddChar k ℂ),
      N<ringChar k → geoForm 3 F → effective F=N+2 → ψ≠1 → ∀ (r f : ℕ),4≤r → r+f<N → (r=4 → 0<f) →
      geometricShape N r f (geometric F) →
      fitsFifth (fun z : Vec k (n+n) ↦ if front z∈vertex F then 0 else scalarPiece ψ F Set.univ
        (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) 2 b := by
  obtain ⟨d,table⟩ := oppositeCubic_fitsFifth quadraticAndScalarSums_proved (N+2) (by omega)
  obtain ⟨b,lift⟩ := fitsFifth_scalarPiece_surjectivePullback (N+2) n d
  refine ⟨b,?_⟩
  intro k _ _ F ψ char geo eff nt r f four moving active shape
  have nz (i : ℕ) (positive : 0 < i) (small : i < ringChar k) : (i:k)≠0 :=
    fun zero ↦ small.not_ge (Nat.le_of_dvd positive ((ringChar.spec k i).mp zero))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by omega)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by omega)⟩
  let ι := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (3:k))⟩
  obtain ⟨P,model,floor,stack,⟨t,_,peak⟩,_⟩ := shape
  obtain ⟨G,L,J,split,eq,full,geoG⟩ := residueCubic_effectiveQuotient (by omega : 3<ringChar k) geo eff
  have onto : Function.Surjective L := fun v ↦ ⟨J v,split v⟩
  let D := geometricMap L
  have geom : geometric F=linearPullback D (geometric G) := eq ▸ linearPullback_baseChange _ L G
  have size : finrank (Alg k) (Vec (Alg k) N × Vec (Alg k) 2)=N+2 := by simp [finrank_prod]
  have frame : P.hasModel (geometric G) := (presents_effectiveQuotient_iff size D (geometricQuotient_surjective L onto)
    (fun x ↦ geom ▸ eval_linearPullback D x (geometric G)) ((effective_baseChange G).trans full) _).mp model
  have cubic : (geometric G).IsHomogeneous 3 := geoG.1.map ι
  have dims := RegularRadical.stacked_rank_add_radical P
  rw [stack] at dims
  have costs := oppositeRankStrata cubic ((effective_baseChange G).trans full) P frame floor four
    (fun h ↦ by have := active h;omega) ⟨t,peak⟩
  let V := (⊥ : Submodule (Alg k) (Vec (Alg k) (N+2)))
  have away (x : Vec k (N+2)) : geomGrid (V:Set _) x ↔ x=0 := by
    change extendVec ι x=0 ↔ x=0
    simp [extendVec,_root_.funext_iff]
  have small := table k G ψ V geoG.1 full nt (by omega) (fun j ↦ by simpa [V] using costs j)
  let E := ({0} : Set (Vec k (N+2)))
  let keep := fun (_ _ : Vec k (N+2)) (a r : k) ↦ r≠0 ∧ a= -r
  have original := lift k L onto ψ nt G Set.univ E keep 2 (by norm_num)
    (by simpa only [E,Set.mem_singleton_iff,away] using small)
  have vtx := surjectiveQuotient_vertex_of_effective L onto G eq eff
  rw [vtx,eq]
  simpa only [E,Set.mem_singleton_iff,SetLike.mem_coe,LinearMap.mem_ker,Set.preimage_univ,keep] using original

end DimensionGrowth.MovingRadical
