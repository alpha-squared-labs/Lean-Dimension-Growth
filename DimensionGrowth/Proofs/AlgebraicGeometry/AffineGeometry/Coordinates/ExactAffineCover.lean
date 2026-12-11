/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.ExactAffineDilation
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.FiniteFieldPlaneCurveCount
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! The full coefficient gain keeps one logarithm in the degree of
the auxiliary section, uniformly in the integral affine equation. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- The logarithm of an unbounded coefficient height costs at most
one logarithm of the point height with its original negative exponent. -/
private theorem oneLog_coverCost {a b : ℝ} (ha : 0≤a) (hb : 0<b) :
    ∃ D > (0:ℝ), ∀ T h : ℝ, 2≤T → 0<h →
      1+Real.log (2*T)+T^a*h^(-b)*(1+Real.log (2*h)) ≤
        D*(1+Real.log (2*T))*(1+T^a*h^(-b)) := by
  let D₀ := 1+1/b
  let D₁ := 1+Real.log 2+a/b
  have twoLog : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨max D₀ D₁,lt_max_of_lt_left (by dsimp only [D₀]; positivity),?_⟩
  intro T h big hp
  have tp : 0<T := by linarith
  let L := 1+Real.log (2*T)
  have one : 1≤L := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have logT : Real.log T≤L := by dsimp only [L]; rw [Real.log_mul (by norm_num) tp.ne']; linarith
  let y := T^a*h^(-b)
  have yp : 0<y := mul_pos (Real.rpow_pos_of_pos tp _) (Real.rpow_pos_of_pos hp _)
  have logs : Real.log y=a*Real.log T-b*Real.log h := by
    simp only [y,Real.log_mul (Real.rpow_pos_of_pos tp _).ne' (Real.rpow_pos_of_pos hp _).ne',
      Real.log_rpow tp,Real.log_rpow hp]; ring
  have entropy := mul_le_mul_of_nonneg_left (Real.log_le_self (inv_nonneg.mpr yp.le)) yp.le
  rw [Real.log_inv,mul_inv_cancel₀ yp.ne',logs] at entropy
  have mix : y*Real.log h≤(a/b)*Real.log T*y+1/b := by
    apply (mul_le_mul_iff_of_pos_right hb).mp
    calc y*Real.log h*b ≤ a*Real.log T*y+1 := by linarith only [entropy]
         _ = _ := by field_simp
  have base : L+1/b≤D₀*L := by
    dsimp only [D₀]
    linarith only [le_mul_of_one_le_right (one_div_nonneg.mpr hb.le) one]
  have w : 1+Real.log 2+(a/b)*Real.log T≤D₁*L := by
    dsimp only [D₁]
    linarith only [le_mul_of_one_le_right (by linarith : 0≤1+Real.log 2) one,
      mul_le_mul_of_nonneg_left logT (div_nonneg ha hb.le)]
  rw [Real.log_mul (by norm_num) hp.ne']
  change L+y*(1+(Real.log 2+Real.log h))≤max D₀ D₁*L*(1+y)
  calc
    _ ≤ D₀*L+D₁*L*y := by linarith only [mix,base,mul_le_mul_of_nonneg_right w yp.le]
    _ ≤ (max D₀ D₁)*L+((max D₀ D₁)*L)*y := add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left ..) (zero_le_one.trans one))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans one)) yp.le)
    _ = _ := by ring

/-- One logarithm and the exact exponent 1/√d suffice in the original
affine chart, also for the cubic and quartic endpoints. -/
theorem fixedDegreeAffine_logCut (K : Type) [Field K] [NumberField K] (d : ℕ) (degree : 2≤d) :
    ∃ D > (0:ℝ), ∀ (f : Poly K 3) (B : ℝ), f.totalDegree=d →
      geoForm d (homogeneousComponent d f) → 2≤B → ∃ (m : ℕ) (H : Poly K 4),
        (m:ℝ)≤D*B^(1/Real.sqrt (d:ℝ))*Real.log (3*B) ∧ H.IsHomogeneous m ∧
        ¬dilatedHomogenization f d 1 0 ∣ H ∧ ∀ x∈zeroBox f B, eval (Fin.snoc x 1) H=0 := by
  obtain ⟨M,mOne,C,cOne,dilate⟩ := fixedDegreeAffine_exactDilation K 2 d
  obtain ⟨P,cover⟩ : projectiveCoverAt K 2 d := publishedCover.1 K 2 d (by decide) degree
  let r := Real.sqrt (d:ℝ)
  let a := 3/(2*r)
  let b := 1/(2*(d:ℝ)*r)
  have dp : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have rp : 0<r := Real.sqrt_pos.mpr dp
  have bp : 0<b := by dsimp only [b]; positivity
  obtain ⟨A,ap,absorb⟩ := oneLog_coverCost (a:=a) (by dsimp only [a]; positivity) bp
  let E := M^a*(C⁻¹)^(-b)
  let J := 2+Real.log 2+Real.log M
  have mp := zero_lt_one.trans_le mOne
  have cp := zero_lt_one.trans_le cOne
  have ep : 0<E := mul_pos (Real.rpow_pos_of_pos mp _) (Real.rpow_pos_of_pos (inv_pos.mpr cp) _)
  have lm := Real.log_nonneg mOne
  have lt₂ : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have jp : 0<J := by dsimp only [J]; linarith
  let P' := max 1 P
  have pp : 0<P' := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨P'*A*J*(1+E),by positivity,?_⟩
  intro f B df top big
  have bo : 1≤B := by linarith
  have bPos := zero_lt_one.trans_le bo
  obtain ⟨l,nl,v,gain,pts⟩ := dilate f B big df.le top.irreducible.ne_zero
  let G := dilatedHomogenization f d l v
  let h := coeffHeight G
  have hp : 0<h := Height.mulHeight_pos _
  have tBig : 2≤M*B := big.trans (le_mul_of_one_le_left bPos.le mOne)
  have tn := mul_pos mp bPos
  have lower : C⁻¹*B^(d:ℝ)≤h := by
    rw [Real.rpow_natCast,inv_mul_eq_div,div_le_iff₀ cp,mul_comm]; exact gain
  let U := B^(1/r)
  let L := Real.log (3*B)
  have uOne : 1≤U := Real.one_le_rpow bo (by positivity)
  have logOne : 1≤L := (by linarith [Real.log_three_gt_d9] : (1:ℝ)≤Real.log 3).trans
    (Real.log_le_log (by norm_num) (by linarith))
  have logB : Real.log B≤L := Real.log_le_log bPos (by linarith)
  have logT : 1+Real.log (2*(M*B))≤J*L := by
    rw [Real.log_mul (by norm_num) tn.ne',Real.log_mul mp.ne' bPos.ne']
    dsimp only [J]
    linarith only [logB,le_mul_of_one_le_right (by linarith : 0≤1+Real.log 2+Real.log M) logOne]
  have main : (M*B)^a*h^(-b)≤E*U := calc
    _ ≤ (M*B)^a*(C⁻¹*B^(d:ℝ))^(-b) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) lower (neg_nonpos.mpr bp.le)) (by positivity)
    _ = E*B^(a+(d:ℝ)*(-b)) := by
      rw [Real.mul_rpow mp.le bPos.le,Real.mul_rpow (inv_pos.mpr cp).le (Real.rpow_nonneg bPos.le _),
        ←Real.rpow_mul bPos.le,Real.rpow_add bPos]
      dsimp only [E]; ring
    _ = E*U := by
      have ex : a+(d:ℝ)*(-b)=1/r := by dsimp only [a,b]; field_simp; ring
      rw [ex]
  have bracket : 1+(M*B)^a*h^(-b)≤(1+E)*U := by linarith only [main,uOne]
  have geo : geoForm d G := dilatedHomogenization_geo top nl v
  obtain ⟨m,W,deg,hom,proper,van⟩ := cover G (M*B) geo tBig
  have budget := absorb (M*B) h tBig hp
  have cap : projectiveCoverCost 2 d (M*B) h ≤ A*(J*L)*((1+E)*U) := by
    have prod := mul_le_mul (mul_le_mul_of_nonneg_left logT ap.le) bracket
      (by positivity : 0≤1+(M*B)^a*h^(-b)) (by positivity : 0≤A*(J*L))
    exact (show projectiveCoverCost 2 d (M*B) h ≤ _ by
      simpa only [projectiveCoverCost,Nat.cast_ofNat,←Real.sqrt_eq_rpow,neg_div,
        show (2:ℝ)+1=3 by norm_num,a,b,r] using budget).trans prod
  have raw := (mul_le_mul_of_nonneg_right (le_max_right 1 P)
    (zero_le_one.trans (projectiveCoverCost_one_le 2 d tBig (Height.one_le_mulHeight _)))).trans
      (mul_le_mul_of_nonneg_left cap pp.le)
  obtain ⟨H,homH,propH,read⟩ := dilatedHomogenization_pullbackCut nl v hom proper
  refine ⟨m,H,(deg.trans raw).trans_eq (by dsimp only [P',U,L,r]; ring),homH,propH,?_⟩
  intro x hx
  rw [read]
  apply (dilationPoint_mem_iff nl hom).mp (van ⟨(dilationPoint_mem_iff nl geo.1).mpr ?_,pts x hx.1⟩)
  exact (dilatedHomogenization_chart f df.le l v x).trans (by rw [hx.2,mul_zero])

end DimensionGrowth
