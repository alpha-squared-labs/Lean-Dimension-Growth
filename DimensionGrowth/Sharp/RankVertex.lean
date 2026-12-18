/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.Cone
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexBoxes
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

public import DimensionGrowth.Sharp.FibreLayers
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.SharpProjectiveConeBoxes

/-! A short vertex quotient within a fixed family. Here the family is
specified by the effective rank, which is unchanged by a surjection. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.SharpHeavy

def estimate (K : Type) [Field K] [NumberField K] (m c : ℕ) : Prop :=
  ∃ C > (0:ℝ), ∀ F : Poly K m, geoForm 3 F → effective F = c → ∀ B ≥ (2:ℝ),
    CardBound (atHeight (hypersurface F) B) (C*B^(m-2))

theorem squareEstimate (K : Type) [Field K] [NumberField K] (m c : ℕ) (hm : 4 ≤ m)
    (prev : estimate K m c) :
    ∃ q > (0:ℝ), ∀ G : Poly K m, geoForm 3 G → effective G = c → SharpBox.squares {x | eval x G = 0} q := by
  obtain ⟨a,ha,proj⟩ := prev
  obtain ⟨q,hq,cone⟩ := sharpConeBox_of_projectiveCount K m ((m-2:ℕ):ℝ) a
    (by exact_mod_cast (show 2 ≤ m-2 by omega)) ha
  refine ⟨q,hq,?_⟩
  intro G geo rankF e B hB
  let F := linearPullback e.symm.toLinearMap G
  have values (x) : eval x F = eval (e.symm x) G := eval_linearPullback _ x G
  have geoF : geoForm 3 F := surjectiveQuotient_geoForm e.toLinearMap e.surjective geo
    (fun x ↦ by simpa only [LinearEquiv.coe_toLinearMap,e.symm_apply_apply] using (values (e x)).symm)
  have rankIso : effective F = c :=
    (surjectiveQuotient_effective e.symm.toLinearMap e.symm.surjective values).trans rankF
  have cost := cone F 3 geoF.1 (fun R hr ↦ by
    simpa only [Real.rpow_natCast] using proj F geoF rankIso R hr) B hB
  rw [Real.rpow_natCast] at cost
  refine cost.subset ?_
  rintro _ ⟨⟨x,(hx : eval x G = 0),rfl⟩,box⟩
  exact ⟨box,(values (e x)).trans (by rwa [e.symm_apply_apply])⟩

theorem integralVertex (K : Type) [Field K] [NumberField K]
    (a m t : ℕ) (hm : 4 ≤ m)
    (base : estimate K m t) (A : ℝ) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (a+m)) (G : Poly K m) (L : Vec K (a+m) →ₗ[K] Vec K m),
      geoForm 3 F → effective F = t → Function.Surjective L → (∀ x, eval x F = eval (L x) G) →
      ∀ B : ℝ, 1 ≤ B → relMinimum (LinearMap.ker L) a ≤ A*B →
        CardBound (zeroBox F B) (C * B^(a+m-2)) := by
  classical
  obtain ⟨D, hD, frames⟩ := shortVertexImageWidths K (a+m) m
  obtain ⟨H, hH, fibres⟩ := shortVertexFibreBounds K (a+m) a A
  obtain ⟨q,hq,common⟩ := squareEstimate K m t hm base
  obtain ⟨c,cp,points⟩ := sharpRectangleFactors K m (by omega) q hq
  have dp := zero_lt_one.trans_le hD
  have hp := zero_lt_one.trans_le hH
  refine ⟨c*D*H, by positivity, ?_⟩
  intro F G L geo rankF onto values B unit short
  have bp := zero_lt_one.trans_le unit
  let U := LinearMap.ker L
  have rank := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, finrank_fin_fun, finrank_fin_fun] at rank
  have ur : finrank K U = a := by dsimp [U]; omega
  have nr : finrank K (coordinateAnnihilator U) = m := by
    have := coordinateAnnihilator_rank U
    omega
  obtain ⟨P, w, surj, kernel, units, product, maps⟩ := frames U nr
  obtain ⟨_, fibre⟩ := fibres U ur B unit short
  let e := (L.quotKerEquivOfSurjective onto).symm.trans
    ((Submodule.quotEquivOfEq (LinearMap.ker L) (LinearMap.ker P) kernel.symm).trans
      (P.quotKerEquivOfSurjective surj))
  have changeCoord (x) : e (L x) = P x := by simp [e, Submodule.quotEquivOfEq_mk]
  let S := {y : Vec K m | eval y G = 0}
  let T (i : Fin m) := w i * B
  let I := e '' S ∩ rectBox T
  have rankG := (surjectiveQuotient_effective L onto values).symm.trans rankF
  have pts := points S (common G (surjectiveQuotient_geoForm L onto geo values) rankG) e w B unit units
  have candidates : CardBound I (c * B^(m-2) * (D*planeHeight U)) :=
    pts.weaken (mul_le_mul_of_nonneg_left product (by positivity))
  let lift (y : Vec K m) := (surj y).choose
  have preimage (y : Vec K m) : P (lift y) = y := (surj y).choose_spec
  let sectionPts (y : I) := translateSet U (lift y.val) ∩ integralBox K (a+m) B
  have cover (x : Vec K (a+m)) (hx : x ∈ zeroBox F B) : ∃ y : I, x ∈ sectionPts y := by
    have inside : P x ∈ I := ⟨⟨L x, (values x).symm.trans hx.2, changeCoord x⟩, maps B unit hx.1⟩
    refine ⟨⟨P x,inside⟩, ?_, hx.1⟩
    change x-lift (P x) ∈ U
    rw [← kernel, LinearMap.mem_ker, map_sub, preimage, sub_self]
  have jp : 0 < planeHeight U := Height.mulHeight_pos _
  have bound := cardBound_of_set_cover candidates (zeroBox F B) sectionPts cover
    (by positivity : 0 ≤ H*B^a/planeHeight U) (fun y ↦ fibre (lift y.val))
  refine bound.weaken (le_of_eq ?_)
  rw [show a+m-2 = a+(m-2) by omega, pow_add]
  field_simp


theorem shortSeven
    (K : Type) [Field K] [NumberField K] (r m : ℕ) (hm : 7 ≤ m) (D : ℝ) (hD : 0 < D)
    (base : sharp K m (fun F _ ↦ effective F = 7)) :
    sharp K (r+m) (fun F B ↦ effective F = 7 ∧
      ∃ (G : Poly K 7) (L : Vec K (r+m) →ₗ[K] Vec K 7), Function.Surjective L ∧
        (∀ x, eval x F = eval (L x) G) ∧ relMinimum (LinearMap.ker L) r ≤ D*B) := by
  obtain ⟨a,ha,applyBase⟩ := base
  have family : estimate K m 7 := by
    refine ⟨a,ha,?_⟩
    intro F geo rank B hB
    have t := applyBase F geo B hB rank
    rw [add_zero,←Nat.cast_ofNat (n:=2),←Nat.cast_sub (by omega : 2 ≤ m),Real.rpow_natCast] at t
    exact t
  have : NeZero (r+m) := ⟨by omega⟩
  let idCoord := LinearEquiv.refl K (Vec K (r+m))
  obtain ⟨M,hM,transfer⟩ := projectiveBoxInCoordinates idCoord
  obtain ⟨C,hC,count⟩ := integralVertex K r m 7 (by omega) family (2*D)
  have mp := zero_lt_one.trans_le hM
  refine ⟨C*M^(r+m-2),by positivity,?_⟩
  rintro F geo B hB ⟨rank,G,L,onto,values,short⟩
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have enough : r ≤ finrank K (LinearMap.ker L) := by omega
  obtain ⟨P,Q,sur,factors,minBound⟩ := shortQuotient_of_minimum (r := r) (m := m) L G enough
    (mul_nonneg hD.le (by linarith)) short
  have newValues (x) := (values x).trans (factors x)
  have bo : 1 ≤ B := by linarith
  have enlarge : B ≤ M*B := le_mul_of_one_le_left (zero_le_one.trans bo) hM
  have raw := count F P Q geo rank sur newValues (M*B) (bo.trans enlarge)
    (minBound.trans (by rw [←mul_assoc]; gcongr))
  have idForm : linearPullback idCoord.toLinearMap F = F := MvPolynomial.funext fun x ↦ eval_linearPullback _ x F
  have pts := transfer F geo.1 B bo
  rw [idForm] at pts
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr pts).trans (raw.2.trans_eq ?_)⟩
  rw [show ((r+m:ℕ):ℝ)-2+0 = ((r+m-2:ℕ):ℝ) by rw [Nat.cast_sub (by omega : 2 ≤ r+m)]; norm_num,Real.rpow_natCast,mul_pow,mul_assoc]

end DimensionGrowth.SharpHeavy
