/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentFrameCurves
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.NongeometricCurvePoints
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! Counts on auxiliary components stated in the original retained fibre.
The original curves need not be given by integral equations of bounded
height. All changes of variables act on the same set of rational points. -/

@[expose] public noncomputable section
open Filter NumberField Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {K k : Type} [Field K] [NumberField K] [Field k]

/-- Integral lifts on the indicated original projective component. -/
def retainedComponentPoints (red : 𝓞 K →+* k) (f : Poly (𝓞 K) 3) (B Y : ℝ)
    (r : Vec k 3) (I : Ideal (Poly K 4)) : Set (Vec (𝓞 K) 3) :=
  {x ∈ retainedClassPoints red f B Y r | Fin.snoc (fun j ↦ (x j:K)) 1 ∈ zeroLocus K I}

omit [NumberField K] in
theorem integralLifts_count {n : ℕ} {S : Set (Vec (𝓞 K) n)} {T : Set (Vec K n)} {N : ℝ}
    (on : Set.MapsTo (fun x : Vec (𝓞 K) n ↦ fun i ↦ (x i:K)) S T) (count : CardBound T N) :
    CardBound S N := by
  have inj : Function.Injective (fun x : Vec (𝓞 K) n ↦ fun i ↦ (x i:K)) :=
    fun x y eq ↦ funext fun i ↦ RingOfIntegers.coe_injective (congrFun eq i)
  exact ⟨Set.Finite.of_injOn on inj.injOn count.1,
    (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ on inj.injOn count.1)).trans count.2⟩

theorem retainedClass_gradient {red : 𝓞 K →+* k} {f : Poly (𝓞 K) 3} {B Y : ℝ}
    {r : Vec k 3} {a : Vec (𝓞 K) 3} (ha : a ∈ retainedClassPoints red f B Y r) :
    let l := fun i ↦ red (eval a (pderiv i f))
    l ≠ 0 ∧ ∀ y : Vec (𝓞 K) 3, l ⬝ᵥ (red ∘ y) = 0 → (∀ i, integralWidth (y i:K) Y) → y = 0 := by
  intro l
  obtain ⟨j,hj⟩ := ha.1.2.1
  refine ⟨fun zero ↦ hj (congrFun zero j),fun y pair small ↦ ha.1.2.2 y small ?_⟩
  simpa only [RingHom.mem_ker,jetLinear,map_sum,map_mul,l,dotProduct,Function.comp_apply] using pair

/-- At large height the frame gives integral short-box representatives
for every retained point in this residue. -/
theorem retainedClass_shortFrame (K : Type) [Field K] [NumberField K] (ζ : ℝ) :
    ∃ L ≥ (2:ℝ), ∀ᶠ B : ℝ in atTop, ∀ (k : Type) [Field k] [Fintype k] (red : 𝓞 K →+* k),
    Function.Surjective red → (Fintype.card k).Prime →
    let P := ((RingHom.ker red).absNorm:ℝ)
    B^(9/22:ℝ) ≤ P → P ≤ 2*B^(9/22:ℝ) → ∀ (f : Poly (𝓞 K) 3) (r : Vec k 3),
    let S := retainedClassPoints red f B (B^(3/22-ζ)) r
    ∀ a ∈ S, ∃ F : TangentResidueFrame red f a,
      3^(Module.finrank ℚ K)*(∏ v, (F.U v)^v.mult) ≤ L*P^(1/3:ℝ)*B^(2*ζ) ∧
      ∀ x ∈ S, ∃ z ∈ integralBox K 3 (L*B^(5/11+ζ)), F.toOriginal z = fun i ↦ (x i:K) := by
  obtain ⟨L,hL,frame⟩ := retainedTangent_frame K
  refine ⟨2*L,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop (by norm_num : 0 < (9/22:ℝ))).eventually_gt_atTop L]
    with B one large
  intro k _ _ red sur hp P lo hi f r S a ha
  have bp := zero_lt_one.trans_le one
  let Y := B^(3/22-ζ)
  obtain ⟨smooth,short⟩ := retainedClass_gradient ha
  obtain ⟨F,arch,cover⟩ := frame k red sur hp (large.trans_le lo) f a Y (Real.rpow_pos_of_pos bp _)
    ha.1.1.1 smooth short
  refine ⟨F,?_,fun x hx ↦ ?_⟩
  · have scale := (retainedFrame_scales (ζ := ζ) bp lo hi).2
    calc
      _ ≤ L*(P/Y^2) := arch.trans_eq (mul_div_assoc ..)
      _ ≤ L*(2*P^(1/3:ℝ)*B^(2*ζ)) := mul_le_mul_of_nonneg_left scale (by linarith)
      _ = _ := by ring
  obtain ⟨z,coords,box⟩ := cover B bp.le ha.1.1.2 x hx.1.1.1 (congrFun (hx.2.trans ha.2.symm)) hx.1.1.2
  have width : L*B/(P*Y) ≤ 2*L*B^(5/11+ζ) := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (retainedFrame_scales (ζ := ζ) bp lo hi).1 (by linarith : 0 ≤ L)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg bp.le _))
  let ι := algebraMap (𝓞 K) K
  refine ⟨ι ∘ z,⟨fun i ↦ (z i).property,fun i v ↦ ((box i).2 v).trans width⟩,funext fun i ↦ ?_⟩
  change _ + _ * _ = _
  rw [← ι.map_mulVec F.A z i]
  exact (coords i).symm

/-- At large height the frame gives integral short-box representatives
for every retained point in this residue. -/
theorem retainedClass_shortBox (K : Type) [Field K] [NumberField K] (ζ : ℝ) :
    ∃ L ≥ (2:ℝ), ∀ᶠ B : ℝ in atTop, ∀ (k : Type) [Field k] [Fintype k] (red : 𝓞 K →+* k),
    Function.Surjective red → (Fintype.card k).Prime →
    let P := ((RingHom.ker red).absNorm:ℝ)
    B^(9/22:ℝ) ≤ P → P ≤ 2*B^(9/22:ℝ) → ∀ (f : Poly (𝓞 K) 3) (r : Vec k 3),
    let S := retainedClassPoints red f B (B^(3/22-ζ)) r
    ∀ a ∈ S, ∃ F : TangentResidueFrame red f a,
      ∀ x ∈ S, ∃ z ∈ integralBox K 3 (L*B^(5/11+ζ)), F.toOriginal z = fun i ↦ (x i:K) := by
  obtain ⟨L,hL,frames⟩ := retainedClass_shortFrame K ζ
  refine ⟨L,hL,?_⟩
  filter_upwards [frames] with B frame
  intro k _ _ red sur hp P lo hi f r S a ha
  obtain ⟨F,_,box⟩ := frame k red sur hp lo hi f r a ha
  exact ⟨F,box⟩

/-- The uniform degree budget in the short box applies directly to the
original retained points on the degree-at-least-m components. -/
theorem CurveCountingInput.retainedClass_higherDegrees (curvesIn : CurveCountingInput) (K : Type) [Field K] [NumberField K]
    {ζ : ℝ} (hz : 0 ≤ ζ) :
    ∃ (L C : ℝ) (κ : ℕ), 2 ≤ L ∧ 0 < C ∧ ∀ᶠ B : ℝ in atTop,
    ∀ (k : Type) [Field k] [Fintype k] (red : 𝓞 K →+* k), Function.Surjective red → (Fintype.card k).Prime →
    let P := ((RingHom.ker red).absNorm:ℝ)
    B^(9/22:ℝ) ≤ P → P ≤ 2*B^(9/22:ℝ) → ∀ (f : Poly (𝓞 K) 3) (r : Vec k 3),
    let Y := B^(3/22-ζ)
    let T := L*B^(5/11+ζ)
    (retainedClassPoints red f B Y r).Nonempty → ∀ (m b : ℕ), 2 ≤ m →
      ∀ (I : Fin b → Ideal (Poly K 4)) (δ : Fin b → ℕ),
      (∀ i, IsProjectiveIdeal (I i)) → (∀ i, DimDegree (I i) 1 (δ i)) →
      ∀ D : ℝ, (∑ i, (δ i:ℝ)) ≤ D →
      CardBound {x | ∃ i, m ≤ δ i ∧ x ∈ retainedComponentPoints red f B Y r (I i)}
        (C*(D^2 + m*D*T^(1/(m:ℝ)))*(Real.log (3*T))^κ) := by
  obtain ⟨L,hL,frames⟩ := retainedClass_shortBox K ζ
  obtain ⟨C,κ,hC,curve⟩ := curvesIn.affineCurveFamily_degreeBudget K
  refine ⟨L,C,κ,hL,hC,?_⟩
  filter_upwards [frames,eventually_ge_atTop (1:ℝ)] with B selectFrame one
  intro k _ _ red sur hp P lo hi f r Y T ne m b hm I δ pr deg D budget
  obtain ⟨a,ha⟩ := ne
  obtain ⟨F,box⟩ := selectFrame k red sur hp lo hi f r a ha
  let e := (firstToLastChart K 3).symm.trans F.projectiveCoordinates
  have chart (z : Vec K 3) : e (Fin.snoc z 1) = Fin.snoc (F.toOriginal z) 1 := by
    change F.projectiveCoordinates ((firstToLastChart K 3).symm _) = _
    rw [← firstToLastChart_apply,(firstToLastChart K 3).symm_apply_apply,F.projectiveCoordinates_chart]
  let J (i) := linearChangeIdeal e (I i)
  have width : 2 ≤ T := hL.trans (le_mul_of_one_le_right (by linarith : 0 ≤ L) (Real.one_le_rpow one (by linarith)))
  have bound := curve T width m b hm J δ (fun i ↦ linearChangeIdeal_projective e _ (pr i))
    (fun i ↦ linearChangeIdeal_dimDegree e (deg i)) D budget
  let W := {z ∈ integralBox K 3 T | ∃ i, m ≤ δ i ∧ Fin.snoc z 1 ∈ zeroLocus K (J i)}
  have imageBound : CardBound (F.toOriginal '' W) _ :=
    ⟨bound.1.image _,(Nat.cast_le.mpr (Set.ncard_image_le bound.1)).trans bound.2⟩
  apply integralLifts_count _ imageBound
  rintro x ⟨i,di,hx⟩
  obtain ⟨z,wz,original⟩ := box x hx.1
  refine ⟨z,⟨wz,i,di,?_⟩,original⟩
  rw [linearChangeIdeal_points,chart,original]
  exact hx.2

abbrev retainedClass_higherDegrees (pub : Claim.publishedCounting) :=
  (curveCountingInput_of_published pub).retainedClass_higherDegrees

end DimensionGrowth
