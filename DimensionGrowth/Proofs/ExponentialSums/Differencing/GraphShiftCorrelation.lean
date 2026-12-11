/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShearedSliceWeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockOppositeHigh
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! Summation on the original product box along bounded integral
graphs. The shear and its reduction may depend on the displacement. -/

public noncomputable section
open NumberField Module
open scoped SchwartzMap Classical
namespace DimensionGrowth

private def graphIndex {R : Type} [AddCommGroup R] {m s : ℕ} (lift : Vec R m → Vec R s) :
    Vec R s × Vec R m ≃ Vec R (m+s) where
  toFun p := Fin.append p.2 (p.1+lift p.2)
  invFun y := (back y - lift (front y),front y)
  left_inv p := by
    have hd : front (Fin.append p.2 (p.1+lift p.2))=p.2 := funext fun i ↦ Fin.append_left _ _ i
    have tl : back (Fin.append p.2 (p.1+lift p.2))=p.1+lift p.2 := funext fun i ↦ Fin.append_right _ _ i
    simp [hd,tl]
  right_inv y := by
    change Fin.append (front y) ((back y-lift (front y))+lift (front y))=y
    rw [sub_add_cancel]
    exact Fin.append_castAdd_natAdd

/-- The factor B^s from the complementary offsets is valid for a
bounded graph in the actual number-field coordinates. Every head twist
can be estimated on the same prime. The integral graph may change
after choosing the original displacement. -/
theorem originalBox_graphSlices (K : Type) [Field K] [NumberField K] (m s : ℕ)
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (A : ℝ) (ao : 1≤A) :
    ∃ C ≥ (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (t : ℝ) (ht : 0<t), t^(finrank ℚ K)=B →
      (∀ j (x : Vec (𝓞 K) j),cutoffProduct b u t x≠0 → ∀ i,integralWidth (x i:K) (A*B)) →
      ∀ J : Ideal (𝓞 K), ∀ big : J∈primeDyad K (B^(6/5:ℝ)),
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        ∀ [Fintype (𝓞 K ⧸ J)] (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 →
        ∀ (h : Vec (𝓞 K) (m+s)) (G : Vec (𝓞 K) (m+s) → ℂ) (X : ℝ), 0≤X →
        ∀ (lift : Vec (𝓞 K) m → Vec (𝓞 K) s) (L : Vec (𝓞 K ⧸ J) m →ₗ[𝓞 K ⧸ J] Vec (𝓞 K ⧸ J) s),
          let red := Ideal.Quotient.mk J
          (∀ x,red ∘ lift x=L (red ∘ x)) →
          (∀ x,shiftProduct b w t ht (front h) x≠0 → ∀ i,integralWidth (lift x i:K) (A*B)) →
          (∀ (z : Vec (𝓞 K) s) (l : Vec (𝓞 K ⧸ J) m), ‖∑' x,shiftProduct b w t ht (front h) x *
            G (Fin.append x (z+lift x))*ψ (dot l (red ∘ x))‖ ≤ X) →
          ‖∑' y,shiftProduct b w t ht h y * G y‖ ≤ C*B^s*X := by
  let R := (2:ℝ)^(finrank ℚ K)
  have ro : 1≤R := one_le_pow₀ (by norm_num)
  let D := R*A
  have ad : A≤D := le_mul_of_one_le_left (zero_le_one.trans ao) ro
  have do' : 1≤D := ao.trans ad
  let M := R*D
  have dm : D≤M := le_mul_of_one_le_left (zero_le_one.trans do') ro
  have mo := do'.trans dm
  let a := ((3^(finrank ℚ K):ℝ)*D)^s
  have ap : 0≤a := pow_nonneg (mul_nonneg (by positivity) (zero_le_one.trans do')) _
  obtain ⟨c,cp,transfer⟩ := boundedGraph_weightedSum K s b w
  obtain ⟨B₁,sep⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/5)).eventually_gt_atTop (R*M))
  refine ⟨a*c,mul_nonneg ap cp,max 1 B₁,?_⟩
  intro B high t ht vol width J big
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ ψ nontriv h G X xp lift L red mapped lifted twists
  have bo : 1≤B := (le_max_left ..).trans high
  have bp := zero_lt_one.trans_le bo
  have norm : B*B^(1/5:ℝ)≤(J.absNorm:ℝ) := by
    simpa only [show (6/5:ℝ)=1+1/5 by norm_num,Real.rpow_add bp,Real.rpow_one] using big.2.2.1
  have bq := ((le_mul_of_one_le_right bp.le (Real.one_le_rpow bo (by norm_num : (0:ℝ)≤1/5))).trans norm)
  have room : R*(M*B)<(J.absNorm:ℝ) := calc
    _ = (R*M)*B := (mul_assoc ..).symm
    _ < B^(1/5:ℝ)*B := mul_lt_mul_of_pos_right (sep B ((le_max_right ..).trans high)) bp
    _ ≤ _ := (mul_comm ..).le.trans norm
  let e := graphIndex lift
  let U := shiftProduct b w t ht (front (m:=m) (n:=s) h)
  let V := shiftProduct b w t ht (back (m:=m) (n:=s) h)
  let term y := shiftProduct b w t ht h y * G y
  let head (z : Vec (𝓞 K) s) (x : Vec (𝓞 K) m) := U x*G (e (z,x))
  have bounds {j : ℕ} (d : Vec (𝓞 K) j) := shiftProduct_unit_width b u w hw t ht d (A*B) (width j)
  obtain ⟨T,offsets,count⟩ := cutoffGrid (K:=K) s bo do'
  obtain ⟨H,heads,_⟩ := cutoffGrid (K:=K) m bo ao
  obtain ⟨S,whole,_⟩ := cutoffGrid (K:=K) (m+s) bo ao
  have sum : Summable term := summable_of_hasFiniteSupport (S.finite_toSet.subset
    (fun y hy ↦ (whole y).mpr ((bounds h).2 y (left_ne_zero_of_mul (show term y≠0 from hy)))))
  have identity (z : Vec (𝓞 K) s) (x : Vec (𝓞 K) m) : term (e (z,x))=head z x*V (z+lift x) := by
    change shiftProduct b w t ht h (Fin.append x (z+lift x))*G (e (z,x))=_
    rw [shiftProduct_append];dsimp only [head,U,V];ring
  have widen {x : 𝓞 K} {a b : ℝ} (le : a≤b) (ok : integralWidth (x:K) (a*B)) : integralWidth (x:K) (b*B) :=
    ⟨ok.1,fun v ↦ (ok.2 v).trans (mul_le_mul_of_nonneg_right le bp.le)⟩
  have outside (z : Vec (𝓞 K) s) (miss : z∉T) (x : Vec (𝓞 K) m) : head z x*V (z+lift x)=0 := by
    by_contra hit
    have ux : U x≠0 := left_ne_zero_of_mul (show head z x≠0 from left_ne_zero_of_mul hit)
    have vz := (bounds (back h)).2 _ (show V (z+lift x)≠0 from right_ne_zero_of_mul hit)
    apply miss ((offsets z).mpr _)
    intro i
    have w := lifted x ux i
    have neg : integralWidth (-(lift x i:K)) (A*B) := ⟨w.1.neg,fun v ↦ by
      change v.val (-(lift x i:K))^_ ≤ _;rw [v.val.map_neg];exact w.2 v⟩
    have diff := integralWidth_add_same (mul_nonneg (zero_le_one.trans ao) bp.le) (vz i) neg
    simpa [D,R,mul_assoc,Pi.add_apply] using diff
  have total : (∑' y,term y)=∑ z∈T,∑' x,head z x*V (z+lift x) := by
    have prodSum : Summable (fun p : Vec (𝓞 K) s × Vec (𝓞 K) m ↦ term (e p)) := e.summable_iff.mpr sum
    rw [←e.tsum_eq term,prodSum.tsum_prod]
    simp_rw [identity]
    exact tsum_eq_sum (fun z miss ↦ by simp only [outside z miss,tsum_zero])
  have each (z : Vec (𝓞 K) s) (hz : z∈T) : ‖∑' x,head z x*V (z+lift x)‖ ≤ c*X := by
    have fin : (Function.support (head z)).Finite := H.finite_toSet.subset
      (fun x hit ↦ (heads x).mpr ((bounds (front h)).2 x (left_ne_zero_of_mul (show head z x≠0 from hit))))
    apply transfer J big.1 B t ht bo bq vol ψ nontriv m M X mo xp room (back h) (head z) fin
      (fun x ↦ z+lift x) (red ∘ z) L
    · intro x;rw [←mapped x];funext i;simp [red]
    · intro x hx i
      have add := integralWidth_add_same (mul_nonneg (zero_le_one.trans do') bp.le) ((offsets z).mp hz i)
        (widen ad (lifted x (left_ne_zero_of_mul hx) i))
      simpa [M,R,mul_assoc] using add
    · intro y hy i;exact widen (ad.trans dm) ((bounds (back h)).2 y hy i)
    · exact twists z
  change ‖∑' y,term y‖≤_
  rw [total]
  calc
    _ ≤ ∑ _z∈T,c*X := (norm_sum_le ..).trans (Finset.sum_le_sum each)
    _ ≤ (a*B^s)*(c*X) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right count (mul_nonneg cp xp)
    _ = _ := by ring

end DimensionGrowth
