/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.AffineCurveLinearProjection
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.VariableDegreeProjectiveCurves
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.CubicPolarWidths
import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineLineBox
import Mathlib.Tactic

/-! Plane sections on the first affine chart, pulled back through a
bounded projection of the last affine chart of the original curve. -/

public noncomputable section
open MvPolynomial Module NumberField
open scoped Classical
namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K] {N m δ r : ℕ}

/-- A bounded integer row on points with last coordinate one enlarges the
relative width by at most ((N+1)δ)^[K:ℚ]. -/
theorem affineProjection_boxWidth (A : Matrix (Fin m) (Fin (N+1)) ℤ)
    (small : ∀ i j,(A i j).natAbs≤δ) {B : ℝ} (one : 1≤B) (x : Vec K N)
    (box : x∈integralBox K N B) (i : Fin m) :
    integralWidth (intMap A (Fin.snoc x 1) i) ((((N+1:ℕ):ℝ)*δ)^finrank ℚ K*B) := by
  let d := finrank ℚ K
  let R := B^((d:ℝ)⁻¹)
  let z := Fin.snoc (α:=fun _ ↦ K) x 1
  have width (j : Fin (N+1)) : integralWidth (z j) B := by
    cases j using Fin.lastCases with
    | last => simpa [z,integralWidth] using (show IsIntegral ℤ (1:K) ∧ 1≤B from ⟨isIntegral_one,one⟩)
    | cast j => simpa only [z,Fin.snoc_castSucc] using (show integralWidth (x j) B from ⟨box.1 j,box.2 j⟩)
  have coeff (j) : HouseBound (A i j:K) (δ:ℝ) := by
    refine ⟨isIntegral_intCast _,fun v ↦ ?_⟩
    rw [v.map_intCast,Int.norm_eq_abs,←Int.cast_abs,←Nat.cast_natAbs]
    exact_mod_cast small i j
  have terms (j) : HouseBound ((A i j:K)*z j) ((δ:ℝ)*R) :=
    (coeff j).mul (houseBound_of_relativeWidth (zero_le_one.trans one) (width j))
  have sum := (HouseBound.sum_const Finset.univ (fun j _ ↦ terms j)).relativeWidth
  have hR : R^d=B := Real.rpow_inv_natCast_pow (zero_le_one.trans one) finrank_pos.ne'
  simpa only [intMap,z,Finset.card_univ,Fintype.card_fin,←mul_assoc,mul_pow,hR,d] using sum

/-- For any family of proper plane cuts covering the bounded integral
points of the plane image, Bézout on the source costs rδ per cut. -/
theorem affineProjectedCurve_coverCount (I : Ideal (Poly K (N+1)))
    (hi : IsProjectiveIdeal I) (degree : DimDegree I 1 δ)
    (A : Matrix (Fin 3) (Fin (N+1)) ℤ) (F : Poly K 3)
    (chart : A 0=Pi.single (Fin.last N) 1)
    (kernel : RingHom.ker (projectionMap I A)=Ideal.span {F})
    {B T : ℝ} (one : 1≤B)
    (width : ∀ x∈integralBox K N B, ∀ i : Fin 2, integralWidth (intMap A (Fin.snoc x 1) i.succ) T)
    (cuts : Finset (Poly K 3)) (rpos : 0<r) (forms : ∀ H∈cuts,H.IsHomogeneous r ∧ ¬F∣H)
    (cover : ∀ y∈integralBox K 2 T, eval (Fin.cons 1 y) F=0 → ∃ H∈cuts,eval (Fin.cons 1 y) H=0) :
    {x : Vec K N | x∈integralBox K N B ∧ Fin.snoc x 1∈zeroLocus K I}.ncard≤cuts.card*(r*δ) := by
  let sub := aeval (R:=K) (projectionForms (k:=K) A)
  have mem (H) : sub H∈I ↔ F∣H := by
    rw [←Ideal.mem_span_singleton,←kernel]
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  have evalSub (z : Vec K (N+1)) (H : Poly K 3) : eval z (sub H)=eval (intMap A z) H := by
    change aeval (R:=K) z (aeval (projectionForms A) H)=aeval (intMap A z) H
    simp only [comp_aeval_apply,aeval_projectionForms]
  let S := {x : Vec K N | x∈integralBox K N B ∧ Fin.snoc x 1∈zeroLocus K I}
  have finite : S.Finite := (curveIntegralChart_cardLe I hi one).1
  let part (H : Poly K 3) := finite.toFinset.filter (fun x ↦ eval (Fin.snoc x 1) (sub H)=0)
  have budget (H) (hc : H∈cuts) : (part H).card≤r*δ := by
    obtain ⟨hom,proper⟩ := forms H hc
    have hsub : (sub H).IsHomogeneous r := by simpa using hom.aeval (projectionForms A) (projectionForms_hom A)
    obtain ⟨f,num⟩ := curve_proper_form_cut I hi degree _ hsub rpos (fun inside ↦ proper ((mem H).mp inside))
    have maps : Set.MapsTo integralChartPoint (part H : Set _) (idealPoints I ∩ hypersurface (sub H)) := by
      intro x hx
      obtain ⟨inside,van⟩ := Finset.mem_filter.mp hx
      refine ⟨integralChartPoint_ideal hi (finite.mem_toFinset.mp inside).2,(dilationPoint_mem_iff _ hsub).mpr ?_⟩
      simpa only [dilationVector,sub_zero,Fin.append_right_eq_snoc] using van
    simpa using (Set.ncard_le_ncard_of_injOn _ maps integralChartPoint_injective.injOn f).trans num
  have incl : finite.toFinset⊆cuts.biUnion part := by
    intro x hx
    obtain ⟨box,on⟩ := finite.mem_toFinset.mp hx
    let z := Fin.snoc (α:=fun _ ↦ K) x 1
    let y := Fin.tail (intMap A z)
    have first : intMap A z 0=1 := by simp [intMap,chart,Pi.single_apply,ite_mul,z]
    have point : Fin.cons (1:K) y=intMap A z := by rw [←first]; exact Fin.cons_self_tail _
    have valid : y∈integralBox K 2 T := ⟨fun i ↦ (width x box i).1,fun i ↦ (width x box i).2⟩
    have image : eval (Fin.cons 1 y) F=0 := by rw [point,←evalSub]; exact on _ ((mem F).mpr dvd_rfl)
    obtain ⟨H,cut,van⟩ := cover y valid image
    exact Finset.mem_biUnion.mpr ⟨H,cut,Finset.mem_filter.mpr ⟨hx,(evalSub z H).trans (point ▸ van)⟩⟩
  change S.ncard≤_
  rw [Set.ncard_eq_toFinset_card _ finite]
  apply (Finset.card_le_card incl).trans (Finset.card_biUnion_le.trans _)
  simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] using Finset.sum_le_sum budget

end DimensionGrowth
