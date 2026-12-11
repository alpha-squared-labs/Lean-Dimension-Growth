/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicSparse
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NinePhysicalRestrictedShifts
import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalScalarProjection
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalPairBound
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularRadicalFibres
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres

/-! When the binary projection of the displacement vanishes, each
physical scalar pair has at most four normal lines of compatible
centres. The displacement and the exceptional Fourier frequency each
supply two conditions for the upper projected row. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
open Pencil

theorem nineRankThree_conicAxisShift_regularRows (projection : Claim.projectScalarStrata) :
    ∃ (A : ℝ) (b p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)],p₀<ringChar k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (M : Mat k 6),M.IsSymm → M.rank=3 →
      ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → ∀ (V : QuadricConicFrame M B) (C : Vec k 3 → k),
      (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (P : Vec k 18 → Prop),
      (∀ z,P z → Fin.tail (V.coordinates (back (m:=6) (front (n:=9) z)))=0) →
      fitsFifth (fun z : Vec k (9+9) ↦ if P z then quadricRegularCentreScalarPiece F {t : Vec k 3 | t 0≠0} ψ
        (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z))
        (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z)) else 0) A b := by
  obtain ⟨e,p,A,cut⟩ := ninePhysical_restrictedHighSupport
  let D := max (4:ℝ) (A:ℝ)
  have kd : (4:ℝ)≤D := le_max_left ..
  have dp : 0≤D := (by norm_num : (0:ℝ)≤4).trans kd
  obtain ⟨R,b,rp,project⟩ := MovingRadical.supportedScalarProjection_unmasked projection 7 e 38 4 2
    (by decide) (by decide) (by decide) 5 (11/2) D dp (by norm_num) (by norm_num)
  refine ⟨R,b,max p 2,rp,?_⟩
  intro k _ _ _ char F hom M sym rk B bh V C model ψ nt P picked
  let J := (LinearMap.funLeft k k (Fin.succ : Fin 2 → Fin 3)).comp
    (V.coordinates.toLinearMap.comp (LinearMap.funLeft k k (Fin.natAdd 6 : Fin 3 → Fin 9)))
  have onto : Function.Surjective J := by
    intro r
    let t := V.coordinates.symm (Fin.cons 0 r)
    refine ⟨Fin.append (0 : Vec k 6) t,?_⟩
    change Fin.tail (V.coordinates (back (m:=6) (Fin.append (0 : Vec k 6) t)))=r
    rw [show back (m:=6) (Fin.append (0 : Vec k 6) t)=t from funext (Fin.append_right (0 : Vec k 6) t),
      show V.coordinates t=Fin.cons 0 r from V.coordinates.apply_symm_apply _,Fin.tail_cons]
  have rank := J.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_fin_fun,Module.finrank_fin_fun] at rank
  have rankEq : 2+finrank k J.ker=9 := rank
  have small : finrank k J.ker≤7 := by omega
  obtain ⟨T,S,ct,jt,grid,cs,js,off⟩ := cut k ((le_max_left ..).trans_lt char) F hom J.ker small ψ nt
  let X (z : Vec k 18) (s : Vec k 2) := if P z then quadricPhysicalPair F ψ (front (n:=9) z) (back (m:=9) z) s else 0
  let G (z : Vec k 18) := quadricRegularCentreScalarPiece F {t : Vec k 3 | t 0≠0} ψ
    (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z))
    (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z))
  have mean (z : Vec k 18) : scalarPlaneAverage (X z)=if P z then G z else 0 := by
    by_cases yes : P z
    · simpa only [X,yes,ite_true,G] using quadricPhysical_regularAverage F ψ (front (n:=9) z) (back (m:=9) z)
    · simp [X,yes,scalarPlaneAverage]
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have qo : 1≤q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have zero (s : ℝ) : ‖(0:ℂ)‖≤D*q^s := norm_zero.trans_le (mul_nonneg dp (Real.rpow_nonneg qp.le _))
  have each (z : Vec k 18) (s : Vec k 2) : ‖X z s‖≤D*q^(11/2:ℝ) := by
    by_cases yes : P z
    swap
    · rw [show X z s=0 from ite_eq_right yes];exact zero _
    rw [show X z s=_ from ite_eq_left yes]
    by_cases live : s 0*s 1*(s 0+s 1)≠0
    swap
    · rw [quadricPhysicalPair,ite_eq_right live];exact zero _
    let h := front (n:=9) z
    let w := back (m:=9) (n:=9) z
    let d := front (n:=3) h
    let p := back (m:=6) (n:=3) h
    let v := front (n:=3) w
    let l := back (m:=6) (n:=3) w
    let Z := univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p (s 0) (s 1)∈M.mulVecLin.range
    have cap : Z.card≤4*Fintype.card k := by
      rcases Z.eq_empty_or_nonempty with empty|nonempty
      · simp [empty]
      obtain ⟨a,lim,_⟩ := quadricRegularRadical_levelCard M sym B bh d v p _ _ (right_ne_zero_of_mul live) nonempty
      exact lim.trans (V.levelCard a)
    have lim : (Z.card:ℝ)≤4*q := by change _≤4*(Fintype.card k:ℝ);exact_mod_cast cap
    have pair := quadricPhysicalPair_fibreBound F M sym B C model ψ nt (by omega) d v p l s
    change ‖quadricPhysicalPair F ψ (Fin.append d p) (Fin.append v l) s‖≤(Z.card:ℝ)*_ at pair
    rw [show Fin.append d p=h from Fin.append_castAdd_natAdd,show Fin.append v l=w from Fin.append_castAdd_natAdd,rk] at pair
    change ‖quadricPhysicalPair F ψ h w s‖≤D*q^(11/2:ℝ)
    rw [show (11/2:ℝ)=1+((6:ℝ)-((3:ℕ):ℝ)/2) by norm_num,Real.rpow_add qp,Real.rpow_one,←mul_assoc]
    exact pair.trans (mul_le_mul_of_nonneg_right (lim.trans (mul_le_mul_of_nonneg_right kd qp.le)) (Real.rpow_nonneg qp.le _))
  have fit := project k T S X ct jt cs js (by
    intro z active
    have yes : P z := by by_contra no;exact active (by simp [mean,no])
    exact grid z (picked z yes)) (by
    intro z
    exact average_norm_le _ _ ((sum_le_sum (fun s _ ↦ each z s)).trans_eq (by simp [Vec,q,residueSize]))) (by
    intro z s
    exact (each z s).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le qo (by norm_num : (11/2:ℝ)≤5+1)) dp)) (by
    intro z s miss;by_cases yes : P z
    · rw [show X z s=_ from ite_eq_left yes]
      exact (off z s (picked z yes) miss).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg qp.le _))
    · rw [show X z s=0 from ite_eq_right yes];exact zero _)
  simpa only [mean] using fit

end DimensionGrowth
