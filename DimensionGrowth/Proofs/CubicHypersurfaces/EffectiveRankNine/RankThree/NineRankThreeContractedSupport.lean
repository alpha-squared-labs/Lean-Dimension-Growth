/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeContractedLevels
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourFreeSupport
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricRadicalFreeQuadric
import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalScalarProjection
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularPhysicalPairs
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres

/-! A single fixed radical combination, free for all scalar values,
places the regular physical average on the two required supports. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
open Pencil

theorem nineRankThree_freeTest_rows (projection : Claim.projectScalarStrata) :
    ∃ (A : ℝ) (b p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)],p₀<ringChar k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (M : Mat k 6),M.IsSymm → M.rank=3 →
      ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
      (∀ L : Poly k 3,L.IsHomogeneous 1 → L≠0 → ∃ Q∈(quadricRadicalOutputMap M B).range,¬L∣Q) →
      ∀ (C : Vec k 3 → k),(∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (c : M.mulVecLin.ker),c≠0 → ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (P : Vec k (9+9) → Prop),
      (∀ z,P z → c.val ⬝ᵥ front (n:=3) (back (m:=9) z)=0 ∧ eval (back (m:=6) (front (n:=9) z)) (quadricRadicalOutputMap M B c)=0) →
      fitsFifth (fun z : Vec k (9+9) ↦ if P z then quadricRegularCentreScalarPiece F {t : Vec k 3 | t 0≠0} ψ
        (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z))
        (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z)) else 0) A b := by
  obtain ⟨e,p,A,cut⟩ := nineRankFour_free_highSupport
  let D := max (8:ℝ) (A:ℝ)
  have kd : (8:ℝ)≤D := le_max_left ..
  have dp : 0≤D := (by norm_num : (0:ℝ)≤8).trans kd
  obtain ⟨R,b,rp,project⟩ := MovingRadical.supportedScalarProjection_unmasked projection 7 e 39 4 2
    (by decide) (by decide) (by decide) 5 (11/2) D dp (by norm_num) (by norm_num)
  refine ⟨R,b,max p 2,rp,?_⟩
  intro k _ _ _ char F hom M sym rk B bh ess regular C model c nc ψ nt P picked
  let E := k ∙ c
  have dim : finrank k E=1 := finrank_span_singleton nc
  obtain ⟨U,cu,ju,mem⟩ := quadricRadical_subsystemFreeSupport M B bh ess E (by omega)
  have hit : ∃ t : Vec k 3,eval t (quadricRadicalOutputMap M B c)≠0 := by
    by_contra! zero;exact nc (Subtype.ext (ess c.val c.property (fun t ↦ (quadricRadicalOutput_eval M B c t).symm.trans (zero t))))
  obtain ⟨S,cs,js,off⟩ := cut k (by omega) F hom M sym B bh C model c hit ψ nt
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
    have cap : Z.card≤8*Fintype.card k := quadricRadical_unfactoredLevel_card M sym (by omega) B bh ess regular d v p _ _ (right_ne_zero_of_mul live)
    have lim : (Z.card:ℝ)≤8*q := by change _≤8*(Fintype.card k:ℝ);exact_mod_cast cap
    have pair := quadricPhysicalPair_fibreBound F M sym B C model ψ nt (by omega) d v p l s
    change ‖quadricPhysicalPair F ψ (Fin.append d p) (Fin.append v l) s‖≤(Z.card:ℝ)*_ at pair
    rw [show Fin.append d p=h from Fin.append_castAdd_natAdd,show Fin.append v l=w from Fin.append_castAdd_natAdd,rk] at pair
    change ‖quadricPhysicalPair F ψ h w s‖≤D*q^(11/2:ℝ)
    rw [show (11/2:ℝ)=1+((6:ℝ)-((3:ℕ):ℝ)/2) by norm_num,Real.rpow_add qp,Real.rpow_one,←mul_assoc]
    exact pair.trans (mul_le_mul_of_nonneg_right (lim.trans (mul_le_mul_of_nonneg_right kd qp.le)) (Real.rpow_nonneg qp.le _))
  have join {m n : ℕ} (w : Vec k (m+n)) : Fin.append (front (n:=n) w) (back (m:=m) w)=w := Fin.append_castAdd_natAdd
  have fit := project k U S X cu (by simpa only [dim,Nat.reduceAdd] using ju) cs js (by
    intro z active
    have yes : P z := by by_contra no;exact active (by simp [mean,no])
    have point := mem (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z)) (back (m:=6) (front (n:=9) z))
      (back (m:=6) (back (m:=9) z)) (by
        intro a ha
        obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp ha
        obtain ⟨freq,shift⟩ := picked z yes
        simpa only [Submodule.coe_smul_of_tower,smul_dotProduct,map_smul,smul_eq_C_mul,map_mul,eval_C,freq,shift,smul_zero,mul_zero] using And.intro trivial trivial)
    simpa only [join] using point) (by
    intro z
    exact average_norm_le _ _ ((sum_le_sum (fun s _ ↦ each z s)).trans_eq (by simp [Vec,q,residueSize]))) (by
    intro z s
    exact (each z s).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le qo (by norm_num : (11/2:ℝ)≤5+1)) dp)) (by
    intro z s miss;by_cases yes : P z
    · rw [show X z s=_ from ite_eq_left yes]
      exact (off z s (picked z yes).1 (picked z yes).2 miss).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg qp.le _))
    · rw [show X z s=0 from ite_eq_right yes];exact zero _)
  simpa only [mean] using fit

end DimensionGrowth
