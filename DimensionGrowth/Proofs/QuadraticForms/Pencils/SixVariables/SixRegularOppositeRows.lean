/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularOppositeStrata
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularGroundPencil
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeRows
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeOriginal
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback

/-! The unmasked opposite-scalar Fourier transform on the original
finite residue grid, with arbitrary vertex and all actual frequencies. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
open DimensionGrowth.MovingEightOpposite
namespace DimensionGrowth.SixRegular

theorem unmasked_fitsFifth :
    ∃ B : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 8) (ψ : AddChar k ℂ), F.IsHomogeneous 3 → effective F=8 → ψ≠1 → ringChar k≠2 →
      geoModel (geometric F) →
      fitsFifth (k:=k) (n:=8) (fun z : Vec k (8+8) ↦ if front (m:=8) (n:=8) z=0 then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front (m:=8) (n:=8) z) (back (m:=8) (n:=8) z)) 2 B := by
  obtain ⟨B,len,rows⟩ := oppositeCubic_rankRows quadraticAndScalarSums_proved 8 shiftCost (fun m _ ↦ by
    unfold shiftCost; split_ifs <;> decide)
  refine ⟨B,?_⟩
  intro k _ _ _ _ F ψ hom effective nt odd model
  let ι := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (3:k))⟩
  obtain ⟨low,medium⟩ := opposite_codim (hom.map ι) model
  let E : Submodule (Alg k) (Vec (Alg k) 8) := ⊥
  have table := rows k F ψ E hom effective nt odd (fun m ↦ by
    unfold shiftCost
    split_ifs with two four
    · exact restrict_cost (fun _ h ↦ h.2.le.trans two) low
    · exact restrict_cost (fun _ h ↦ h.2.le.trans four) medium
    · exact Or.inr ⟨by decide,(affineDim_mono (Set.subset_univ _)).trans_eq (by simp [affineDim_univ])⟩)
  refine ⟨_,len,fun a mem ↦ table_budget mem,?_⟩
  have test (x : Vec k 8) : geomGrid (E:Set _) x ↔ x=0 := by
    change extendVec ι x=0 ↔ x=0
    simp [extendVec,_root_.funext_iff]
  simpa only [test] using table

theorem original_fitsFifth (n : ℕ) :
    ∃ B : ℕ, ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n) (ψ : AddChar k ℂ),
      3<ringChar k → geoForm 3 F → ψ≠1 → effective F=8 → geoModel (geometric F) →
      fitsFifth (fun z : Vec k (n+n) ↦ if front z∈vertex F then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) 2 B := by
  obtain ⟨d,base⟩ := unmasked_fitsFifth
  obtain ⟨B,lift⟩ := fitsFifth_scalarPiece_surjectivePullback 8 n d
  refine ⟨B,?_⟩
  intro k _ _ F ψ char geo nt eff moving
  have nonzero (j : ℕ) (lo : 0<j) (hi : j≤3) : (j:k)≠0 := fun z ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k j).mp z))
  let : NeZero (2:k) := ⟨by simpa using nonzero 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using nonzero 3 (by decide) (by decide)⟩
  let ι := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  obtain ⟨G,L,J,right,eq,full,geoG⟩ := residueCubic_effectiveQuotient char geo eff
  have onto : Function.Surjective L := fun y ↦ ⟨J y,right y⟩
  let Q := (L.toMatrix'.map ι).mulVecLin
  have geom : geometric F=linearPullback Q (geometric G) := eq ▸ linearPullback_baseChange ι L G
  obtain ⟨P,model,minRank,reg⟩ := moving
  have size : finrank (Alg k) (Vec (Alg k) 6 × Vec (Alg k) 2)=8 := by simp [finrank_prod]
  have modelG : P.hasModel (geometric G) := (presents_effectiveQuotient_iff size Q (geometricQuotient_surjective L onto)
    (fun x ↦ geom ▸ eval_linearPullback Q x (geometric G)) ((effective_baseChange G).trans full) _).mp model
  let keep := fun (_ _ : Vec k 8) (a r : k) ↦ r≠0 ∧ a= -r
  let E := ({0} : Set (Vec k 8))
  have rows := base k G ψ geoG.1 full nt (by omega) ⟨P,modelG,minRank,reg⟩
  have total := lift k L onto ψ nt G Set.univ E keep 2 (by norm_num) (by simpa [E,keep] using rows)
  have vtx := surjectiveQuotient_vertex_of_effective L onto G eq eff
  rw [vtx]
  simpa only [eq,E,Set.mem_singleton_iff,SetLike.mem_coe,LinearMap.mem_ker,Set.preimage_univ,keep] using total

end DimensionGrowth.SixRegular
