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

public import DimensionGrowth.Sharp.DoubleHigh
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.SharpProjectiveConeBoxes

/-! A short vertex quotient within a fixed family. Here the family is
specified by the singular codimension, which is unchanged by a surjection. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.SharpDouble

def estimate (K : Type) [Field K] [NumberField K] (m c : ℕ) : Prop :=
  ∃ C > (0:ℝ), ∀ F : Poly K m, geoForm 3 F → singularCodim F c → ∀ B ≥ (2:ℝ),
    CardBound (atHeight (hypersurface F) B) (C*B^(m-2))

theorem squareEstimate (K : Type) [Field K] [NumberField K] (m c : ℕ) (hm : 4 ≤ m)
    (prev : estimate K m c) :
    ∃ q > (0:ℝ), ∀ G : Poly K m, geoForm 3 G → singularCodim G c → SharpBox.squares {x | eval x G = 0} q := by
  obtain ⟨a,ha,proj⟩ := prev
  obtain ⟨q,hq,cone⟩ := sharpConeBox_of_projectiveCount K m ((m-2:ℕ):ℝ) a
    (by exact_mod_cast (show 2 ≤ m-2 by omega)) ha
  refine ⟨q,hq,?_⟩
  intro G geo codim e B hB
  let F := linearPullback e.symm.toLinearMap G
  have values (x) : eval x F = eval (e.symm x) G := eval_linearPullback _ x G
  have geoF : geoForm 3 F := surjectiveQuotient_geoForm e.toLinearMap e.surjective geo
    (fun x ↦ by simpa only [LinearEquiv.coe_toLinearMap,e.symm_apply_apply] using (values (e x)).symm)
  have codF : singularCodim F c :=
    (singularCodim_surjectiveQuotient_of_pullback e.symm.toLinearMap e.symm.surjective rfl c).mpr codim
  have cost := cone F 3 geoF.1 (fun R hr ↦ by
    simpa only [Real.rpow_natCast] using proj F geoF codF R hr) B hB
  rw [Real.rpow_natCast] at cost
  refine cost.subset ?_
  rintro _ ⟨⟨x,(hx : eval x G = 0),rfl⟩,box⟩
  exact ⟨box,(values (e x)).trans (by rwa [e.symm_apply_apply])⟩

theorem integralVertex (K : Type) [Field K] [NumberField K]
    (a m t : ℕ) (hm : 4 ≤ m)
    (base : estimate K m t) (A : ℝ) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (a+m)) (G : Poly K m) (L : Vec K (a+m) →ₗ[K] Vec K m),
      geoForm 3 F → singularCodim F t → Function.Surjective L → (∀ x, eval x F = eval (L x) G) →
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
  intro F G L geo codim onto values B unit short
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
  have eq : F = linearPullback L G := MvPolynomial.funext fun x ↦
    (values x).trans (eval_linearPullback L x G).symm
  have codG := (singularCodim_surjectiveQuotient_of_pullback L onto eq t).mp codim
  have pts := points S (common G (surjectiveQuotient_geoForm L onto geo values) codG) e w B unit units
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

end DimensionGrowth.SharpDouble
