/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularZeroCentre
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricGroundFlagRows
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricResidueFlagDescent
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient

/-! For a positive descended span in nine variables and transverse rank
at least four, carry the entire zero-centre scalar table back to the
original hyperplane, endpoints, displacement and frequency. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- Transfer a fitted zero-centre table from an aligned normal frame. -/
theorem nineDescended_zeroCentrePullback (b : ℕ) : ∃ j,∀ (k : Type) [Field k] [Fintype k]
    (F : Poly k 9) (H : Submodule k (Vec k 9)) (L : Vec k 9 ≃ₗ[k] Vec k 9),
    (∀ v,v∈H ↔ back (m:=6) (n:=3) (L v) 0=0) →
    let G := linearPullback L.symm.toLinearMap F
    ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ K : ℝ,0≤K →
    fitsFifth (fun z : Vec k (9+9) ↦ let h : Vec k 9 := front z; let w : Vec k 9 := back z
      let p : Vec k 3 := back h
      if p 0=0 then 0 else quadricZeroCentreScalarPieceOn G (fun _ ↦ True) {t : Vec k 3 | t 0≠0}
        ψ (front (n:=3) h) (front (n:=3) w) p (back (m:=6) w)) K b →
    fitsFifth (n:=9) (fun z ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
      scalarPiece ψ F {x | x∉H} (fun h x s r ↦ s*r*(s+r)≠0 ∧ x+(r/(s+r)) • h∈H) (front z) (back z)) K j := by
  classical
  obtain ⟨j,lift⟩ := fitsFifth_scalarPiece_surjectivePullback 9 9 b
  refine ⟨j,?_⟩
  intro k _ _ F H L hit G ψ nt K nn table
  have eq : F=linearPullback L.toLinearMap G := frame_inverse_pullback L F
  let O := {x : Vec k 9 | back (m:=6) (n:=3) x 0≠0}
  let keep := fun h x : Vec k 9 ↦ fun s r : k ↦ s*r*(s+r)≠0 ∧ back (m:=6) (n:=3) (x+(r/(s+r)) • h) 0=0
  have value (h w : Vec k 9) : quadricZeroCentreScalarPieceOn G (fun _ ↦ True) {t : Vec k 3 | t 0≠0}
      ψ (front (m:=6) (n:=3) h) (front (m:=6) (n:=3) w) (back (m:=6) (n:=3) h) (back (m:=6) (n:=3) w)=scalarPiece ψ G O keep h w := by
    unfold quadricZeroCentreScalarPieceOn
    rw [show Fin.append (front (m:=6) (n:=3) h) (back (m:=6) (n:=3) h)=h from Fin.append_castAdd_natAdd,
      show Fin.append (front (m:=6) (n:=3) w) (back (m:=6) (n:=3) w)=w from Fin.append_castAdd_natAdd]
    simp only [and_true]
    rfl
  have ungated : fitsFifth (n:=9) (fun z ↦ scalarPiece ψ G O keep (front z) (back z)) K b := by
    apply table.of_norm_le
    intro z
    let h := front (n:=9) z
    let w := back (m:=9) z
    let p := back (m:=6) (n:=3) h
    change ‖scalarPiece ψ G O keep h w‖≤‖if p 0=0 then 0 else _‖
    rw [←value]
    by_cases hy : p 0=0
    · rw [ite_eq_left hy,quadricZeroCentre_standard_noNormalShift G ψ _ _ p _ hy]
    · rw [ite_eq_right hy]
  have lifted := lift k L.toLinearMap L.surjective ψ nt G O ∅ keep K nn (by simpa only [Set.mem_empty_iff_false,ite_false] using ungated)
  have mask : {x : Vec k 9 | x∉H}=L.toLinearMap ⁻¹' O := Set.ext fun x ↦ not_congr (hit x)
  have cut : (fun (h x : Vec k 9) (s r : k) ↦ s*r*(s+r)≠0 ∧ x+(r/(s+r)) • h∈H)=
      (fun h x ↦ keep (L.toLinearMap h) (L.toLinearMap x)) := by
    funext h x s r
    simp only [keep,hit,map_add,map_smul,LinearEquiv.coe_toLinearMap]
  rw [mask,cut]
  apply lifted.of_norm_le
  intro z
  rw [←eq]
  by_cases gone : geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) <;> simp [gone]

theorem nineDescended_zeroCentreOriginal_rows (gauss : Claim.quadraticAndScalarSums) :
    ∃ (C : ℝ) (b : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
      3<Fintype.card k → ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 →
      ∀ (H U : Submodule k (Vec k 9)) (A : Submodule (Alg k) (Vec (Alg k) 9)) (R : ℕ),
      normalFlag (geometric F) A (baseSpace U) (baseSpace H) R → finrank k U=6 → 4≤R →
      (∃ d∈baseSpace U,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
        scalarPiece ψ F {x | x∉H} (fun h x s r ↦ s*r*(s+r)≠0 ∧ x+(r/(s+r)) • h∈H) (front z) (back z)) C b := by
  obtain ⟨K,b,nn,rows⟩ := NineRegular.zeroCentre_original_rows_of_rank_at_least_four gauss
  obtain ⟨j,lift⟩ := nineDescended_zeroCentrePullback b
  refine ⟨K,j,nn,?_⟩
  intro k _ _ _ _ _ size F hom eff H U A R flag width rank active ψ nt
  obtain ⟨D,ground⟩ := normalFlag_ground_of_span hom flag
  have pos := normalFlag_positive_ground hom ground.2.1 active
  obtain ⟨E,M,B,c,sym,rk,bh,_,span,hyper,model,output⟩ := normalFlag_quadricBlockFrame hom ground width
  let L := E.trans (splitEndpointCoordinates k 6 3).symm
  let G := linearPullback L.symm.toLinearMap F
  have eq : F=linearPullback L.toLinearMap G := frame_inverse_pullback L F
  have cub := homogeneous_linearPullback L.symm.toLinearMap hom
  have geff : effective G=9 := le_antisymm (effective_le_variables G)
    (eff.symm.le.trans (eq ▸ effective_pullback_le_effective L.toLinearMap G))
  have std (x : Vec k 6) (t : Vec k 3) : eval (Fin.append x t) G=quadricZeroCentreModel M B (fun z ↦ eval z c) x t := by
    have pre : L.symm (Fin.append x t)=E.symm (x,t) := by
      change E.symm ((splitEndpointCoordinates k 6 3) ((splitEndpointCoordinates k 6 3).symm (x,t)))=_
      rw [LinearEquiv.apply_symm_apply]
    rw [show G=_ from rfl,eval_linearPullback,show L.symm.toLinearMap (Fin.append x t)=E.symm (x,t) from pre,model]
  have hit (v) : v∈H ↔ back (m:=6) (n:=3) (L v) 0=0 := by
    change v∈H ↔ Fin.append (E v).1 (E v).2 ((0:Fin 3).natAdd 6)=0
    rw [Fin.append_right,hyper]
  exact lift k F H L hit ψ nt K nn
    (rows k size G cub geff M sym (rk ▸ rank) B bh (blockOutput_positive hom ground pos E B span hyper output) _ std ψ nt)

end DimensionGrowth
