/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalLastPlane
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalSelectedPlane
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalDenseGrid
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres
import DimensionGrowth.DependencyTypes

/-! The count for pencils with moving radicals. The remaining free normal plane at tangent rank six
splits by the original degree-minus-one and degree-one coefficients.
The sparse scalar part saves a half-power and the dense part has
codimension seven in the original displacement-frequency coordinates. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay RegularRadical MovingEightPair

theorem lastPlaneRows_proof : lastPlaneRows := by
  obtain ⟨A,p,oneA,sparse⟩ := sparsePlane_average 18
  obtain ⟨b,C,q,rows⟩ := selectedFreePlaneRows 7 6 18 3 1 (by decide) (by decide) (by decide) (by decide)
    (11/2) A (by linarith) (by norm_num) (by norm_num)
  obtain ⟨B,grid⟩ := densePlaneGrid
  let d := 18+Fintype.card Bool*(18+max 19 B)+Fintype.card Bool
  refine ⟨C+1,b+d,max 2 (max p q),?_⟩
  intro k _ _ _ _ char char7 r f four proper line empty act lo lo' P F geo full dim model floor upper I u H pos cap enough hom nz M chart live ψ nt zero van six big
  subst r
  have field : ringChar k≤Fintype.card k := Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k))
  obtain ⟨s,t,hs,ht,apart⟩ := independentOnFiniteOpen H hom nz enough
  let V := curveFrequencySpace P M.test
  have rk := (curveFrequencySpace_rank P M.test s t hs ht apart (by omega : finrank k P.commonRadical≤1)
    (fun h ↦ (by omega : False).elim) (fun t on ↦ (chart t on).1)).2 van
  have small : finrank k V≤5 := by change finrank k (curveFrequencySpace P M.test)≤5;omega
  obtain ⟨S,cx,cod,land⟩ := grid k (by omega) P I F geo.1 full model floor M.test s t hs ht apart chart van small
  let T := freeCurveTerm P F ψ M.test M
  let keep := densePhysical (principalPencil P I) I F
  let Q := residueSize k
  have nn := Real.rpow_nonneg (show 0≤Q from Nat.cast_nonneg _) (6:ℝ)
  have fixed (z a) : ‖T z a‖≤Q^(6:ℝ) := by
    dsimp only [T,freeCurveTerm];split_ifs
    · have hi := genericPair_planeBound ψ nt (by omega) geo.1 P model M.test M (fun t on ↦ (chart t on).1) z a
      norm_num [Q] at hi ⊢;exact hi
    · exact norm_zero.trans_le nn
  have avg (z) : ‖scalarPlaneAverage (T z)‖≤Q^(6:ℝ) := by
    apply average_norm_le
    exact (sum_le_sum (fun a _ ↦ fixed z a)).trans_eq (by simp [Vec,Q,residueSize])
  let bad (z : Vec k 18) : ℂ := if front (m:=9) (n:=9) z=0 then 0 else if keep z then scalarPlaneAverage (T z) else 0
  have rare := rows k (by omega) (by omega) P I F geo.1 full model u H pos cap hom chart van s t hs ht apart
    (by change 3≤7-finrank k V+min (7-6) 2;omega) ψ nt (fun z ↦ ¬keep z)
    (fun z miss ↦ sparse k (by omega) P I F geo.1 model u H pos cap hom chart van ψ nt z miss) (fun z a ↦ by
      apply (fixed z a).trans
      norm_num only [Nat.cast_ofNat,show (7:ℝ)-6/2+(1+1)/2+1=6 by norm_num]
      exact le_mul_of_one_le_left nn oneA)
  have heavy : fitsFifth (n:=9) bad 1 d := by
    apply supportedFifthRows 7 B 7 (by decide) 6 1 (by norm_num) (by norm_num) (by decide) S cx cod
    · intro z
      rw [one_mul];dsimp only [bad];split_ifs <;> first | exact norm_zero.trans_le nn | exact avg z
    · intro z live
      dsimp only [bad] at live
      split_ifs at live with shift dense
      · exact (live rfl).elim
      · obtain ⟨g,v⟩ := freeCurve_live P F ψ M.test M z live
        exact land z g v dense
      · exact (live rfl).elim
  have both := fitsFifth_add (Nat.cast_nonneg C) (by norm_num : (0:ℝ)≤1) rare heavy
  rw [Nat.cast_add,Nat.cast_one]
  convert both using 1
  funext z
  dsimp only [bad,T]
  by_cases shift : front (m:=9) (n:=9) z=0 <;> by_cases seen : keep z <;> simp [shift,seen,M]

theorem movingRadicals_proof (regular : Claim.largeRegularModuloRadical) (seven : Claim.cubicSevenfolds) : Claim.movingRadicals :=
  movingRadicals_of_lastPlane regular seven lastPlaneRows_proof

theorem movingRadicals_inference (E : EtaleData) : Inference.movingRadicals E :=
  fun _ _ _ _ _ _ seven regular _ _ ↦ movingRadicals_proof regular seven

end DimensionGrowth.MovingRadical
