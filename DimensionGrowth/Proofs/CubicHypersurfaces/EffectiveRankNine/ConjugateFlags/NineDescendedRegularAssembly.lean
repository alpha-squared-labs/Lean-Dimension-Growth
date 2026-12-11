/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineDescendedZeroCentreRows
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularCentreRows
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricMarkedEndpointAdmissible
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows

/-! To establish the full nonopposite table of a positive descended
rank-five flag it suffices to bound the regular scalar piece in a
linear frame which gives the same distinguished endpoint hyperplane. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineRankFive_descendedRegularToOriginal (gauss : Claim.quadraticAndScalarSums) (C : ℝ) (b : ℕ) (cp : 0≤C) :
    ∃ (K : ℝ) (j : ℕ),0≤K ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
      3<Fintype.card k → ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 → ∀ (H U : Submodule k (Vec k 9))
      (A : Submodule (Alg k) (Vec (Alg k) 9)),normalFlag (geometric F) A (baseSpace U) (baseSpace H) 5 → finrank k U=6 →
      (∃ d∈baseSpace U,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0) →
      ∀ (L : Vec k 9 ≃ₗ[k] Vec k 9),(∀ v,v∈H ↔ back (m:=6) (n:=3) (L v) 0=0) →
      let G := linearPullback L.symm.toLinearMap F
      (∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦ quadricRegularCentreScalarPiece G {t : Vec k 3 | t 0≠0} ψ
        (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z)) (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z))) C b) →
      let O := {x : Vec (Alg k) 9 | x∉baseSpace H}
      admissibleOpen (baseSpace H) O j ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ s r ↦ s*r*(s+r)≠0) (front z) (back z)) K j := by
  classical
  obtain ⟨A,d,nn,singular⟩ := nineDescended_zeroCentreOriginal_rows gauss
  obtain ⟨m,lift⟩ := fitsFifth_scalarPiece_surjectivePullback 9 9 b
  refine ⟨A+C,max 13 (d+m),add_nonneg nn cp,?_⟩
  intro k _ _ _ _ _ size F hom eff H U D flag width active L hit G regular O
  have adm := quadricMarkedEndpointOpen_admissible hom eff flag (show finrank (Alg k) (baseSpace U)+3=9 by rw [baseSpace_finrank,width]) none
  have mark : quadricMarkedEndpointOpen (geometric F) D (baseSpace U) (baseSpace H) 5 none=O := by
    ext v
    exact ⟨And.left,fun off ↦ ⟨off,fun _ bad ↦ (by decide : (5:ℕ)≠4) bad |>.elim⟩⟩
  rw [mark] at adm
  obtain ⟨cx,V,n,len,vh,cut,stable⟩ := adm
  refine ⟨⟨cx.enlarge (le_max_left ..),V,n,len.trans (le_max_left ..),vh,cut,stable⟩,?_⟩
  intro ψ nt
  let Q := {x : Vec k 9 | back (m:=6) (n:=3) x 0≠0}
  let keep := fun h x : Vec k 9 ↦ fun s r : k ↦ s*r*(s+r)≠0 ∧ quadricCentreCoefficient (back (m:=6) x) (back (m:=6) h) s r≠0
  have eq : F=linearPullback L.toLinearMap G := frame_inverse_pullback L F
  have table := regular ψ nt
  have physical (h w : Vec k 9) : quadricRegularCentreScalarPiece G {t : Vec k 3 | t 0≠0} ψ
      (front (n:=3) h) (front (n:=3) w) (back (m:=6) h) (back (m:=6) w)=scalarPiece ψ G Q keep h w := by
    unfold quadricRegularCentreScalarPiece
    rw [show Fin.append (front (m:=6) (n:=3) h) (back (m:=6) (n:=3) h)=h from Fin.append_castAdd_natAdd,
      show Fin.append (front (m:=6) (n:=3) w) (back (m:=6) (n:=3) w)=w from Fin.append_castAdd_natAdd]
    rfl
  simp_rw [physical] at table
  have raised := lift k L.toLinearMap L.surjective ψ nt G Q ∅ keep C cp (by simpa only [Set.mem_empty_iff_false,ite_false] using table)
  let plus (h x : Vec k 9) (s r : k) := s*r*(s+r)≠0 ∧ x+(r/(s+r)) • h∉H
  have keepEq : plus=(fun h x ↦ keep (L.toLinearMap h) (L.toLinearMap x)) := by
    funext h x s r
    apply propext (and_congr_right fun good ↦ ?_)
    rw [hit,map_add,map_smul]
    exact (not_congr (quadricCentre_coefficient_zero_iff (back (m:=6) (L x)) (back (m:=6) (L h)) s r (right_ne_zero_of_mul good))).symm
  let gone (z : Vec k (9+9)) := geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z)
  have mask : {x : Vec k 9 | x∉H}=L.toLinearMap ⁻¹' Q := Set.ext fun v ↦ not_congr (hit v)
  have second : fitsFifth (n:=9) (fun z ↦ if gone z then 0 else scalarPiece ψ F {x | x∉H} plus (front z) (back z)) C m := by
    rw [keepEq,mask]
    apply raised.of_norm_le
    intro z
    rw [←eq]
    by_cases off : gone z <;> simp [off]
  have first := singular k size F hom eff H U D 5 flag width (by decide) active ψ nt
  have both := fitsFifth_add nn cp first second
  have grid : {x | geomGrid O x}={x : Vec k 9 | x∉H} := Set.ext fun x ↦
    not_congr (SetLike.ext_iff.mp (show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H) x)
  rw [grid]
  apply (both.enlarge (le_max_right ..)).of_norm_le
  intro z
  by_cases off : gone z
  · simp [gone] at off
    simp [off,gone]
  change _≤‖(if gone z then 0 else _) + (if gone z then 0 else _)‖
  simp only [show ¬geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) from off,off,ite_false]
  apply le_of_eq (congrArg norm _)
  simp only [plus,scalarPiece,phaseSum,←mul_add,←Finset.sum_add_distrib,Set.mem_ofPred_eq]
  apply congrArg _
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases on : x+(r/(a+r)) • front z∈H <;> simp [on]

end DimensionGrowth
