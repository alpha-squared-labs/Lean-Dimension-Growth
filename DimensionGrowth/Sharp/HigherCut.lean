/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.DilatedHomogenization
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.FiniteFieldPlaneCurveCount
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.AuxiliaryCovers
import Mathlib.Tactic

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeAffineCover

/-! Preserve both the leading coefficient height and the dilation gain. The spare power
is uniform in the affine equation, including all its lower-degree coefficients. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

def StrictCutAt {K : Type} [Field K] [NumberField K] (f : Poly K 3) (d : ℕ) (B U : ℝ) : Prop :=
  ∃ (m : ℕ) (H : Poly K 4), (m:ℝ) ≤ U ∧ H.IsHomogeneous m ∧
    ¬ dilatedHomogenization f d 1 0 ∣ H ∧ ∀ x ∈ zeroBox f B, eval (Fin.snoc x 1) H = 0

def Claim.sharpHigherCut : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), 5 ≤ d →
    ∃ ρ > (0:ℝ), ∃ D > (0:ℝ), ∀ (f : Poly K 3) (B : ℝ), f.totalDegree = d →
      geoForm d (homogeneousComponent d f) → 2 ≤ B → StrictCutAt f d B (D*B^(1/2-ρ))

theorem retainedAffineDilation (K : Type) [Field K] [NumberField K] (n d : ℕ)
    {ξ : ℝ} (pos : 0<ξ) (small : ξ≤1) :
    ∃ M ≥ (1:ℝ), ∃ C ≥ (1:ℝ), ∀ (f : Poly K n) (B : ℝ), 2≤B → f.totalDegree=d →
      homogeneousComponent d f≠0 → ∃ (l : K) (nl : l≠0) (a : Vec K n),
        (B^(d:ℝ)*coeffHeight (homogeneousComponent d f))^(1-ξ) ≤ C*coeffHeight (dilatedHomogenization f d l a) ∧
        ∀ x∈integralBox K n B, (dilationPoint a nl x).mulHeight ≤ M*B := by
  classical
  obtain ⟨T,C,one,specialize⟩ := affineDilation_specialization K n d pos small
  let shift (t : ℤ) (i : Fin n) := t^((d+1)^i.val)
  obtain ⟨M,mOne,points⟩ := dilationPoint_box K (T.image shift)
  refine ⟨M,mOne,C,one,?_⟩
  intro f B big deg top
  have bp : 0<B := by linarith
  obtain ⟨l,nl,cube,box⟩ := points B big
  rw [Height.mulHeight₁_pow] at cube
  have scale : B≤Height.mulHeight₁ (l:K) :=
    le_of_pow_le_pow_left₀ (by decide : 3≠0) (Height.mulHeight₁_pos _).le cube
  obtain ⟨t,ht,height⟩ := specialize f ((l:K)^d) deg.le top (pow_ne_zero _ nl)
  let a (i : Fin n) : K := (shift t i : K)
  let Q := dilatedHomogenization f d (l:K) a
  have origin : eval (Fin.append (0 : Vec K n) (1 : Vec K 1)) Q =
      eval (fun i ↦ (t:K)^((d+1)^i.val)) f := by
    change eval (Fin.append (0 : Vec K n) (fun _ ↦ 1)) (dilatedHomogenization f d (l:K) a)=_
    rw [dilatedHomogenization_eval,smul_zero,one_smul,zero_add,homogenized_atOne f deg.le]
    apply congrArg (fun y : Vec K n ↦ eval y f)
    funext i; simp only [a,shift,Int.cast_pow]
  have gain := height Q (dilatedHomogenization_homogeneous f d (l:K) a).totalDegree_le origin
    (dilatedHomogenization_boundary f d (l:K) a)
  have lower : B^(d:ℝ)*coeffHeight (homogeneousComponent d f) ≤
      Height.mulHeight₁ ((l:K)^d)*coeffHeight (homogeneousComponent d f) := by
    rw [Real.rpow_natCast,Height.mulHeight₁_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ bp.le scale d)
      (zero_le_one.trans (Height.one_le_mulHeight _))
  refine ⟨l,nl,a,?_,box _ (Finset.mem_image_of_mem shift ht)⟩
  exact (Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg bp.le _)
    (zero_le_one.trans (Height.one_le_mulHeight _))) lower (sub_nonneg.mpr small)).trans gain


theorem sharpAffineCutWithHeight (K : Type) [Field K] [NumberField K] (d : ℕ) (deg : 3 ≤ d)
    (σ c : ℝ) (hs : 0 ≤ σ) (hc : 0 < c)
    (saving : 2*(d:ℝ)-σ < d*((d:ℝ)^(1/2:ℝ))) :
    ∃ ρ > (0:ℝ), ∃ D > (0:ℝ), ∀ (f : Poly K 3) (B : ℝ), f.totalDegree=d →
      geoForm d (homogeneousComponent d f) → 2 ≤ B →
      c*B^σ ≤ coeffHeight (homogeneousComponent d f) → StrictCutAt f d B (D*B^(1/2-ρ)) := by
  let r := (d:ℝ)^(1/2:ℝ)
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have rp : 0 < r := Real.rpow_pos_of_pos dp _
  let gap := (d:ℝ)*r - (2*d-σ)
  have gp : 0 < gap := sub_pos.mpr saving
  let ξ := min 1 (gap/(2*(d+σ)))
  have xp : 0 < ξ := lt_min one_pos (by positivity)
  have small : ξ ≤ 1 := min_le_left ..
  have reserve : ξ*(2*(d+σ)) ≤ gap := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  let α := 3/(2*r)
  let w := -1/(2*(d:ℝ)*r)
  let γ := ((d:ℝ)+σ)*(1-ξ)
  have strict : α+γ*w < 1/2 := by
    have eq : α+γ*w = (2*(d:ℝ)-σ+ξ*(d+σ))/(2*d*r) := by
      dsimp [α,γ,w]; field_simp; ring
    rw [eq]
    apply (div_lt_iff₀ (by positivity)).mpr
    dsimp only [gap] at reserve gp
    linarith
  let η := min (1/8:ℝ) ((1/2-(α+γ*w))/2)
  have pos : 0 < η := lt_min (by norm_num) (by linarith)
  have beta : α+γ*w ≤ 1/2-2*η := by
    linarith only [show η ≤ (1/2-(α+γ*w))/2 from min_le_right ..]
  have en : 0 ≤ 1/2-2*η := by linarith only [show η ≤ 1/8 from min_le_left ..]
  obtain ⟨M,mOne,C,cOne,dilate⟩ := retainedAffineDilation K 3 d xp small
  obtain ⟨A,ap,cover⟩ := fixedDegreeCover publishedCover.1 K 2 d (by decide) (by omega) η pos
  let c₀ := c^(1-ξ)/C
  have mp := zero_lt_one.trans_le mOne
  have cp := zero_lt_one.trans_le cOne
  have cpos : 0 < c₀ := by dsimp [c₀]; positivity
  let E := M^α*c₀^w
  have ep : 0<E := by dsimp [E]; positivity
  have wNeg : w≤0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  refine ⟨η,pos,A*M^η*(1+E),by positivity,?_⟩
  intro f B deg' top big high
  have bOne : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bOne
  obtain ⟨l,nl,a,gain,points⟩ := dilate f B big deg' top.irreducible.ne_zero
  let Q := dilatedHomogenization f d l a
  have geo : geoForm d Q := dilatedHomogenization_geo top nl a
  have tBig : 2≤M*B := big.trans (le_mul_of_one_le_left bp.le mOne)
  obtain ⟨m,P,cap,hom,proper,van⟩ := cover Q (M*B) geo tBig
  have lower : c₀*B^γ ≤ coeffHeight Q := by
    have le : c*B^((d:ℝ)+σ) ≤ B^(d:ℝ)*coeffHeight (homogeneousComponent d f) := by
      rw [Real.rpow_add bp, mul_left_comm]
      exact mul_le_mul_of_nonneg_left high (by positivity)
    have aux := (Real.rpow_le_rpow (by positivity) le (sub_nonneg.mpr small)).trans gain
    rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul bp.le] at aux
    dsimp only [c₀, γ]
    rw [div_mul_eq_mul_div, div_le_iff₀ cp, mul_comm (coeffHeight _)]
    exact aux
  have term : (M*B)^α*coeffHeight Q^w ≤ E*B^(1/2-2*η) := calc
    _ ≤ (M*B)^α*(c₀*B^γ)^w := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) lower wNeg) (by positivity)
    _ = E*B^(α+γ*w) := by
      rw [Real.mul_rpow mp.le bp.le,Real.mul_rpow cpos.le (Real.rpow_nonneg bp.le _),
        ←Real.rpow_mul bp.le,Real.rpow_add bp]
      dsimp only [E]; ring
    _ ≤ E*B^(1/2-2*η) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bOne beta) ep.le
  have bracket : 1+(M*B)^α*coeffHeight Q^w ≤ (1+E)*B^(1/2-2*η) := by
    linarith only [term,Real.one_le_rpow bOne (show 0≤1/2-2*η by linarith)]
  change (m:ℝ)≤A*(M*B)^η*(1+(M*B)^(((2:ℝ)+1)/(2*r))*coeffHeight Q^w) at cap
  rw [show (2:ℝ)+1=3 by norm_num] at cap
  have size := cap.trans (mul_le_mul_of_nonneg_left bracket (by positivity))
  obtain ⟨H,homH,properH,read⟩ := dilatedHomogenization_pullbackCut nl a hom proper
  refine ⟨m,H,size.trans_eq ?_,homH,properH,?_⟩
  · have powers : B^η*B^(1/2-2*η)=B^(1/2-η) := by
      rw [←Real.rpow_add bp]; congr 1; ring
    rw [Real.mul_rpow mp.le bp.le,←powers]
    ring
  intro x hx
  rw [read]
  apply (dilationPoint_mem_iff nl hom).mp (van ⟨(dilationPoint_mem_iff nl geo.1).mpr ?_,points x hx.1⟩)
  exact (dilatedHomogenization_chart f deg'.le l a x).trans (by rw [hx.2,mul_zero])


theorem Result.sharpHigherCut : Claim.sharpHigherCut := by
  intro K _ _ d hd
  have dp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have four : (4:ℝ)<d := by exact_mod_cast hd
  have root : (2:ℝ) < (d:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.lt_sqrt (show (0:ℝ) ≤ 2 by norm_num)).mpr (by linarith)
  have save : 2*(d:ℝ)-0 < d*((d:ℝ)^(1/2:ℝ)) := by
    rw [sub_zero, mul_comm 2]
    exact mul_lt_mul_of_pos_left root dp
  obtain ⟨ρ,hρ,D,hD,cut⟩ := sharpAffineCutWithHeight K d (by omega) 0 1 le_rfl one_pos save
  refine ⟨ρ,hρ,D,hD,fun f B deg top big ↦ cut f B deg top big ?_⟩
  rw [Real.rpow_zero,one_mul]
  exact Height.one_le_mulHeight _

end DimensionGrowth
