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

public import DimensionGrowth.Sharp.RankCases
public import DimensionGrowth.Sharp.VertexLine

/-! The vertex reduction for any family stable under surjective linear quotients. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.SharpFamily

def stable {K : Type} [Field K] (P : ∀ n : ℕ, Poly K n → Prop) : Prop :=
  ∀ {n m : ℕ} {F : Poly K n} {G : Poly K m} (L : Vec K n →ₗ[K] Vec K m),
    Function.Surjective L → geoForm 3 F → (∀ x, eval x F = eval (L x) G) → P n F → P m G

def estimate (K : Type) [Field K] [NumberField K] (m : ℕ) (P : ∀ n : ℕ, Poly K n → Prop) : Prop :=
  ∃ C > (0:ℝ), ∀ F : Poly K m, geoForm 3 F → P m F → ∀ B ≥ (2:ℝ),
    CardBound (atHeight (hypersurface F) B) (C*B^(m-2))

theorem squareEstimate (K : Type) [Field K] [NumberField K] (m : ℕ) (P : ∀ n : ℕ, Poly K n → Prop) (st : stable P) (hm : 4 ≤ m)
    (prev : estimate K m P) :
    ∃ q > (0:ℝ), ∀ G : Poly K m, geoForm 3 G → P m G → SharpBox.squares {x | eval x G = 0} q := by
  obtain ⟨a,ha,proj⟩ := prev
  obtain ⟨q,hq,cone⟩ := sharpConeBox_of_projectiveCount K m ((m-2:ℕ):ℝ) a
    (by exact_mod_cast (show 2 ≤ m-2 by omega)) ha
  refine ⟨q,hq,?_⟩
  intro G geo rankF e B hB
  let F := linearPullback e.symm.toLinearMap G
  have values (x) : eval x F = eval (e.symm x) G := eval_linearPullback _ x G
  have geoF : geoForm 3 F := surjectiveQuotient_geoForm e.toLinearMap e.surjective geo
    (fun x ↦ by simpa only [LinearEquiv.coe_toLinearMap,e.symm_apply_apply] using (values (e x)).symm)
  have rankIso : P m F := st e.toLinearMap e.surjective geo
    (fun x ↦ by simpa only [LinearEquiv.coe_toLinearMap,e.symm_apply_apply] using (values (e x)).symm) rankF
  have cost := cone F 3 geoF.1 (fun R hr ↦ by
    simpa only [Real.rpow_natCast] using proj F geoF rankIso R hr) B hB
  rw [Real.rpow_natCast] at cost
  refine cost.subset ?_
  rintro _ ⟨⟨x,(hx : eval x G = 0),rfl⟩,box⟩
  exact ⟨box,(values (e x)).trans (by rwa [e.symm_apply_apply])⟩

theorem integralVertex (K : Type) [Field K] [NumberField K]
    (a m : ℕ) (P₀ : ∀ n : ℕ, Poly K n → Prop) (st : stable P₀) (hm : 4 ≤ m)
    (base : estimate K m P₀) (A : ℝ) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (a+m)) (G : Poly K m) (L : Vec K (a+m) →ₗ[K] Vec K m),
      geoForm 3 F → P₀ (a+m) F → Function.Surjective L → (∀ x, eval x F = eval (L x) G) →
      ∀ B : ℝ, 1 ≤ B → relMinimum (LinearMap.ker L) a ≤ A*B →
        CardBound (zeroBox F B) (C * B^(a+m-2)) := by
  classical
  obtain ⟨D, hD, frames⟩ := shortVertexImageWidths K (a+m) m
  obtain ⟨H, hH, fibres⟩ := shortVertexFibreBounds K (a+m) a A
  obtain ⟨q,hq,common⟩ := squareEstimate K m P₀ st hm base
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
  have rankG := st L onto geo values rankF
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



end DimensionGrowth.SharpFamily
namespace DimensionGrowth
open SharpFamily

def Claim.sharpStableVertex : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 4 ≤ m → ∀ P : ∀ n : ℕ, Poly K n → Prop, stable P →
    sharp K m (fun F _ ↦ P m F) → ∀ A > (0:ℝ),
    sharp K (m+1) (fun F B ↦ P (m+1) F ∧ ¬ shortFree F (A*B))

theorem Result.sharpStableVertex : Claim.sharpStableVertex := by
  intro K _ _ m hm P st prev A hA
  rw [Nat.add_comm m 1]
  have base : estimate K m P := by
    obtain ⟨a,ha,h⟩ := prev
    refine ⟨a,ha,?_⟩
    intro F geo rank B hb
    have t := h F geo B hb rank
    rw [add_zero,←Nat.cast_ofNat (n:=2),←Nat.cast_sub (by omega : 2 ≤ m),Real.rpow_natCast] at t
    exact t
  have : NeZero (1+m) := ⟨by omega⟩
  let idCoord := LinearEquiv.refl K (Vec K (1+m))
  obtain ⟨M,hM,transfer⟩ := projectiveBoxInCoordinates idCoord
  obtain ⟨c,hc,count⟩ := integralVertex K 1 m P st hm base A
  have mp := zero_lt_one.trans_le hM
  apply SharpHeavy.toFamily (by omega)
  refine ⟨c*M^(1+m-2),by positivity,?_⟩
  rintro F geo B hB ⟨member,no⟩
  obtain ⟨v,hv,nz⟩ : ∃ v ∈ vertex F ∩ integralBox K (1+m) (A*B), v ≠ 0 := by
    simpa only [shortFree, not_forall, exists_prop] using no
  have bp : 0 < B := by linarith
  let U := LinearMap.ker (Fintype.linearCombination K fun i ↦ pderiv i F)
  obtain ⟨G,L,onto,values,short⟩ := vertexLineQuotient (F:=F) (v:=v) U rfl hv.1 nz (by positivity) hv.2
  have enlarge : B ≤ M*B := le_mul_of_one_le_left bp.le hM
  have raw := count F G L geo member onto values (M*B) (by linarith)
    (short.trans (mul_le_mul_of_nonneg_left enlarge hA.le))
  have idForm : linearPullback idCoord.toLinearMap F = F := MvPolynomial.funext fun x ↦ eval_linearPullback _ x F
  have pointCount := transfer F geo.1 B (by linarith)
  rw [idForm] at pointCount
  refine ⟨atHeight_finite _ _, (Nat.cast_le.mpr pointCount).trans (raw.2.trans_eq ?_)⟩
  rw [mul_pow,mul_assoc]

end DimensionGrowth
