/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeRows
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldSectionRank
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import Mathlib.Algebra.MvPolynomial.Funext

/-! Descent of the unmasked opposite row to the residue-field quotient and
return to every original coordinate and Fourier frequency. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.MovingEightOpposite
variable {k : Type} [Field k]

private abbrev Source (k : Type) := (Vec k 2 × Vec k 2) × ((Vec k 2 × k) × k)

private def grouped : Vec k 8 →ₗ[k] Source k where
  toFun z := ((![z 3,z 4],![z 6,z 7]),((![z 0,z 1],z 5),z 2))
  map_add' u v := by ext i <;> first | fin_cases i <;> rfl | rfl
  map_smul' c v := by ext i <;> first | fin_cases i <;> rfl | rfl

/-- A geometric moving presentation of the original cubic yields the actual
geometric coordinate frame on its given eight-variable surjective quotient. -/
theorem model_quotient_frame [Infinite k] [NeZero (2:k)] {n : ℕ} {F : Poly k n} {G : Poly k 8}
    (Q : Vec k n →ₗ[k] Vec k 8) (eq : F=linearPullback Q G) (hom : G.IsHomogeneous 3) (moving : movingEight F) :
    ∃ (e : Vec k 8 ≃ₗ[k] Vec k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2),
      P.regular ∧ (∀ p : Vec k 2,p≠0 → P.matrix p≠0) ∧ (∀ i,(b i).IsHomogeneous 2) ∧ H.IsHomogeneous 2 ∧ H≠0 ∧
      ∀ a y,eval (e (Fin.append a y)) G=dot a (MovingEightPair.output b H y)+MovingEightPair.remainder P y := by
  obtain ⟨P,b,H,hb,hH,nH,reg,nz,R,onto,vals⟩ := moving
  obtain ⟨S,right⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let M := Q.comp (S.comp grouped)
  have val (a : Vec k 3) (y : Vec k 5) : eval (M (Fin.append a y)) G =
      dot a (MovingEightPair.output b H y)+MovingEightPair.remainder P y := by
    let z := Fin.append a y
    have pt : R (S (grouped z))=grouped z := LinearMap.congr_fun right _
    have fromF : eval (M z) G=eval (S (grouped z)) F := by rw [eq,eval_linearPullback]; rfl
    have shape : z=![a 0,a 1,a 2,y 0,y 1,y 2,y 3,y 4] := by
      funext i
      cases i using Fin.addCases (m:=3) (n:=5) with
      | left i => rw [show z=Fin.append a y from rfl,Fin.append_left]; fin_cases i <;> rfl
      | right i => rw [show z=Fin.append a y from rfl,Fin.append_right]; fin_cases i <;> rfl
    rw [←show z=Fin.append a y from rfl,fromF,vals,pt,shape]
    simp [grouped,MovingEightPair.output,MovingEightPair.remainder,MovingEightPair.normal,dot,Fin.sum_univ_two,Fin.sum_univ_three]
    ring
  have essential := framed_effective (homogeneous_linearPullback M hom) (LinearEquiv.refl k (Vec k 8)) P reg b H hH nH
    (fun a y ↦ (eval_linearPullback M (Fin.append a y) G).trans (val a y))
  have inj := fullRank_cubicFrame_injective M G essential
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj
  exact ⟨LinearEquiv.ofBijective M ⟨inj,surj⟩,P,b,H,reg,nz,hb,hH,nH,val⟩

/-- The complete unmasked opposite-scalar Fourier kernel off the genuine
vertex, uniformly in every finite residue field of characteristic greater
than three and all coefficients of the moving model with any vertex. -/
theorem original_fitsFifth (n : ℕ) :
    ∃ B : ℕ, ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n) (ψ : AddChar k ℂ),
      3<ringChar k → geoForm 3 F → ψ≠1 → effective F=8 → movingEight (geometric F) →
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
  obtain ⟨G,L,J,right,eq,_,geoG⟩ := residueCubic_effectiveQuotient char geo eff
  have onto : Function.Surjective L := fun y ↦ ⟨J y,right y⟩
  let Q := (L.toMatrix'.map ι).mulVecLin
  have geom : geometric F=linearPullback Q (geometric G) := eq ▸ linearPullback_baseChange ι L G
  obtain ⟨e,P,b,H,reg,nz,hb,hH,nH,model⟩ := model_quotient_frame Q geom (geoG.1.map ι) moving
  let keep := fun (_ _ : Vec k 8) (a r : k) ↦ r≠0 ∧ a= -r
  let E := ({0} : Set (Vec k 8))
  have rows := base k G ψ geoG.1 nt (by omega) e P reg nz b hb H hH nH model
  have total := lift k L onto ψ nt G Set.univ E keep 2 (by norm_num) (by simpa [E,keep] using rows)
  have vtx := surjectiveQuotient_vertex_of_effective L onto G eq eff
  rw [vtx]
  simpa only [eq,E,Set.mem_singleton_iff,SetLike.mem_coe,LinearMap.mem_ker,Set.preimage_univ,keep] using total

end DimensionGrowth.MovingEightOpposite
