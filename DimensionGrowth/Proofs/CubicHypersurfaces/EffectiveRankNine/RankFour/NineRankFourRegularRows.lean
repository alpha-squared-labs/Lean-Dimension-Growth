/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourPlaneFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourSilentRows
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables

/-! The complete regular-centre table in transverse rank four on a
descended six-plane of a nine-variable cubic. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.NineRankFour
open Pencil

theorem regular_rows (projection : Claim.projectScalarStrata) :
    ∃ (A : ℝ) (b p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p₀<ringChar k →
    ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (M : Mat k 6),M.IsSymm → M.rank=4 →
    ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
    ∀ (c : Poly k 3),c.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s c) x t) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦
      quadricRegularCentreScalarPiece F {t : Vec k 3 | t 0≠0} ψ
        (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z))
        (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z))) A b := by
  obtain ⟨K,e,p,nK,noFactor⟩ := regular_rows_of_noFactor projection
  obtain ⟨L,f,r,nL,marked⟩ := regular_rows_of_markedFactor projection
  obtain ⟨U,b,s,nU,outside⟩ := regular_outside_critical projection
  obtain ⟨D,t,nD,active⟩ := activeRay_average
  obtain ⟨T,j,u,nT,middle⟩ := free_middle_rows projection D nD
  let o := 18+Fintype.card Bool*(18+max 19 57)+Fintype.card Bool
  let z := 18+Fintype.card Bool*(18+max 19 84)+Fintype.card Bool
  let A := U+2+T+2
  let a := b+o+j+z
  refine ⟨max (max K L) A,max (max e f) a,max (max p r) (max (max s t) (max u 2)),nK.trans ((le_max_left ..).trans (le_max_left ..)),?_⟩
  intro k _ _ _ _ char F hom M sym rk B bh ess c ch model ψ nt
  by_cases base : regularBase M B
  · exact ((noFactor k (by omega) F hom M sym rk B bh ess base _ model ψ nt).monoConstant
      ((le_max_left ..).trans (le_max_left ..))).enlarge ((le_max_left ..).trans (le_max_left ..))
  by_cases div : ∀ P∈(quadricRadicalOutputMap M B).range,X 0∣P
  · exact ((marked k (by omega) F hom M sym rk B bh ess div _ model ψ nt).monoConstant
      ((le_max_right ..).trans (le_max_left ..))).enlarge ((le_max_right ..).trans (le_max_left ..))
  obtain ⟨J,q,m,W,R,nj,factor,jq,unit,mm,rW,rR,land⟩ := normalPlaneFrame M sym rk B bh ess base div
  let G (x : Vec k (9+9)) := scalarPlaneAverage (quadricPhysicalPair F ψ (front (n:=9) x) (back (m:=9) x))
  let E (x : Vec k (9+9)) := critical F M B (front (n:=9) x) (back (m:=9) x)
  let h₀ (x : Vec k (9+9)) := back (m:=6) (n:=3) (front (n:=9) x) 0
  let test (x : Vec k (9+9)) := rayLinear q m (back (m:=9) x)
  let cond (x : Vec k (9+9)) := E x ∧ h₀ x=0 ∧ test x≠0
  have mid := middle k (by omega) F hom M sym rk B bh ess _ model ψ nt cond (fun x h ↦ h.1.1) (by
    intro x hx;dsimp only
    rw [←quadricPhysical_regularAverage F ψ (front (n:=9) x) (back (m:=9) x)]
    exact active k (by omega) F hom M sym rk B bh ess c ch model J nj factor q m jq mm ψ nt _ _ hx.1.1 hx.2.2)
  have nr : fitsFifth (fun x ↦ if E x then 0 else G x) U b := outside k (by omega) F hom M sym rk B bh ess c ch model ψ nt
  have op : fitsFifth (fun x ↦ if E x ∧ h₀ x≠0 then G x else 0) 2 o := openCriticalRows (by omega) F hom M sym rk B bh ess c ch model ψ nt
  have md : fitsFifth (fun x ↦ if cond x then G x else 0) T j := by simpa only [G,quadricPhysical_regularAverage] using mid
  have sil : fitsFifth (fun x ↦ if E x ∧ h₀ x=0 ∧ test x=0 then G x else 0) 2 z :=
    silentRows (by omega) F hom M sym rk B bh ess c ch model q unit m W R rW rR land ψ nt
  have total := fitsFifth_add (show 0≤U+2+T by linarith) (by norm_num : (0:ℝ)≤2)
    (fitsFifth_add (show 0≤U+2 by linarith) nT (fitsFifth_add nU (by norm_num : (0:ℝ)≤2) nr op) md) sil
  apply ((total.monoConstant (le_max_right (max K L) A)).enlarge (le_max_right (max e f) a)).of_norm_le
  intro x
  rw [←quadricPhysical_regularAverage F ψ (front (n:=9) x) (back (m:=9) x)]
  change ‖G x‖≤‖(if E x then 0 else G x)+(if E x ∧ h₀ x≠0 then G x else 0)+(if cond x then G x else 0)+
    (if E x ∧ h₀ x=0 ∧ test x=0 then G x else 0)‖
  by_cases e : E x <;> by_cases h : h₀ x=0 <;> by_cases v : test x=0 <;> simp [cond,e,h,v]

end DimensionGrowth.NineRankFour
