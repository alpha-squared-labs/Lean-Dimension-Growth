/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionCubicDirections
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionNormSublevels
import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibilityGrid
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.CubicPolarWidths

/-! The archimedean first-column average of the short-section counts for cubic fivefolds and
sixfolds, in the original box. All parallel lines use the same direction and the same integral
model. -/

public noncomputable section
open MvPolynomial NumberField Module
namespace DimensionGrowth

/-- Relative width of a cubic value in the original integral box. -/
theorem cubicValue_relativeWidth {K : Type} [Field K] [NumberField K] {n : ℕ}
    {F : Poly K n} (hom : F.IsHomogeneous 3) {H J : ℝ} (hH : 0 ≤ H) (hJ : 0 ≤ J)
    (coeff : largeCoefficients F H) {x : Vec K n} (box : x ∈ integralBox K n J) :
    integralWidth (eval x F) ((((n+2).choose 3 : ℝ)^finrank ℚ K) * H * J^3) := by
  let r := finrank ℚ K
  let root (b : ℝ) := b^((r:ℝ)⁻¹)
  have powRoot (b : ℝ) (hb : 0 ≤ b) : (root b)^r = b :=
    Real.rpow_inv_natCast_pow hb finrank_pos.ne'
  have bound := (homogeneousEval_house hom (Real.rpow_nonneg hH _)
    (pow_nonneg (Real.rpow_nonneg hJ _) 3) (fun m hm ↦ houseBound_of_relativeWidth hH (coeff m hm))
    x (fun i ↦ houseBound_of_relativeWidth hJ ⟨box.1 i, box.2 i⟩)).relativeWidth
  change integralWidth _ (((((n+3-1).choose 3 : ℝ)*root H)*(root J)^3)^r) at bound
  simpa only [show n+3-1 = n+2 by omega, mul_pow, pow_right_comm (root J), powRoot H hH, powRoot J hJ] using bound

private theorem cubicValue_normWindow {K : Type} [Field K] [NumberField K] {z : K}
    {V : ℝ} (unit : 1 ≤ V) (bounds : integralWidth z V) (nz : z ≠ 0) :
    1 ≤ (|Algebra.norm ℚ z|:ℝ) ∧ (|Algebra.norm ℚ z|:ℝ) ≤ V ∧
      ∀ v : InfinitePlace K, (v z)^v.mult ≤ V := by
  let a : 𝓞 K := ⟨z,bounds.1⟩
  have az : (a:K) = z := RingOfIntegers.coe_mk (x := z) bounds.1
  have norm : ((Ideal.span {a}).absNorm : ℝ) = (|Algebra.norm ℚ z|:ℝ) := by
    simpa only [Rat.cast_abs, az] using absNorm_span_eq_abs_fieldNorm a
  have na : a ≠ 0 := fun h ↦ nz (az.symm.trans (by simp [h]))
  have pos : 0 < (Ideal.span {a}).absNorm := Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp na))
  refine ⟨(show (1:ℝ) ≤ (Ideal.span {a}).absNorm by exact_mod_cast pos).trans_eq norm,
    norm.ge.trans (norm_le_relativeWidth (zero_le_one.trans unit) a (az.symm ▸ bounds)), fun v ↦ ?_⟩
  by_cases small : v z ≤ 1
  · exact (pow_le_one₀ (apply_nonneg ..) small).trans unit
  · have mult : v.mult ≤ finrank ℚ K := InfinitePlace.sum_mult_eq (K := K) ▸
        Finset.single_le_sum (f := fun w : InfinitePlace K ↦ w.mult) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
    exact (pow_le_pow_right₀ (le_of_not_ge small) mult).trans (bounds.2 v)

/-- Split a set of original columns into lines parallel to u. Reduction
to the scalar integral coordinate is injective separately on each line. -/
private theorem cubicColumn_lines {K : Type} [Field K] [NumberField K] {n : ℕ}
    {F : Poly K (n+1)} (hom : F.IsHomogeneous 3) (u : Vec K (n+1)) (head : u 0 = 1)
    (lead : eval u F ≠ 0) {S : Finset (Vec K (n+1))} {V α η : ℝ} (unit : 1 ≤ V)
    (integral : ∀ x ∈ S, IsIntegral ℤ (x 0))
    (window : ∀ x ∈ S, 1 ≤ (|Algebra.norm ℚ (eval x F)|:ℝ) ∧
      (|Algebra.norm ℚ (eval x F)|:ℝ) ≤ V ∧ ∀ v : InfinitePlace K, (v (eval x F))^v.mult ≤ V)
    (hη : 0 < η) {D : ℝ}
    (moment : ∀ g : Polynomial K, g.natDegree = 3 → g.leadingCoeff = eval u F →
      (∑ᶠ t ∈ polynomialNormSublevel g V V, (|Algebra.norm ℚ (g.eval (t:K))|:ℝ)^(-α)) ≤ D)
    (Y : Finset (Vec K n)) (covers : ∀ x ∈ S, Fin.tail x - x 0 • Fin.tail u ∈ Y) :
    ∑ x ∈ S, (|Algebra.norm ℚ (eval x F)|:ℝ)^(-α) ≤ (Y.card:ℝ)*D := by
  classical
  let key (x : Vec K (n+1)) := Fin.tail x - x 0 • Fin.tail u
  let point (x : Vec K (n+1)) : 𝓞 K := if h : IsIntegral ℤ (x 0) then ⟨x 0,h⟩ else 0
  have lift (x) (hx : x ∈ S) : (point x:K) = x 0 := by
    simp [point, integral x hx]
    exact RingOfIntegers.coe_mk (x := x 0) (integral x hx)
  have recover (x : Vec K (n+1)) : x 0 • u + Fin.cons 0 (key x) = x := by
    funext i
    cases i using Fin.cases with
    | zero => simp [head]
    | succ i => simp [key, Fin.tail, sub_eq_add_neg, add_left_comm]
  let weight (x : Vec K (n+1)) := (|Algebra.norm ℚ (eval x F)|:ℝ)^(-α)
  obtain ⟨_, _, count⟩ := polynomialNormSublevel_count K 3 (by decide) η hη
  have each (y : Vec K n) : ∑ x ∈ S with key x = y, weight x ≤ D := by
    obtain ⟨g, upper, coeff, val⟩ := sectionCubic_parallelLine hom u (Fin.cons 0 y)
    have deg : g.natDegree = 3 := upper.antisymm (Polynomial.le_natDegree_of_ne_zero (coeff ▸ lead))
    have lc : g.leadingCoeff = eval u F := by rwa [Polynomial.leadingCoeff, deg]
    let A := S.filter (fun x ↦ key x = y)
    have value (x) (hx : x ∈ A) : g.eval (point x:K) = eval x F := by
      obtain ⟨inside, eq⟩ := Finset.mem_filter.mp hx
      rw [lift x inside, val, ← eq, recover]
    have inj : Set.InjOn point (A:Set _) := by
      intro x hx z hz eq
      obtain ⟨sx, kx⟩ := Finset.mem_filter.mp hx
      obtain ⟨sz, kz⟩ := Finset.mem_filter.mp hz
      have t : x 0 = z 0 := (lift x sx).symm.trans ((congrArg (fun b : 𝓞 K ↦ (b:K)) eq).trans (lift z sz))
      calc x = _ := (recover x).symm
           _ = _ := by rw [t, kx, kz]
           _ = z := recover z
    have finite := (count g V V deg unit (zero_le_one.trans unit)).1
    have member (x) (hx : x ∈ A) : point x ∈ finite.toFinset := by
      apply finite.mem_toFinset.mpr
      simp only [polynomialNormSublevel, Set.mem_ofPred_eq, value x hx]
      exact window x (Finset.mem_filter.mp hx).1
    have total := moment g deg lc
    rw [finsum_mem_eq_finite_toFinset_sum _ finite] at total
    apply le_trans _ total
    apply Finset.sum_le_sum_of_injOn point inj (Finset.image_subset_iff.mpr member)
    · exact fun x hx ↦ (congrArg (fun b : K ↦ (|Algebra.norm ℚ b|:ℝ)^(-α)) (value x hx)).ge
    · exact fun t _ _ ↦ Real.rpow_nonneg (by positivity) _
  calc
    _ = ∑ y ∈ Y, ∑ x ∈ S with key x = y, weight x := (Finset.sum_fiberwise_of_maps_to covers weight).symm
    _ ≤ ∑ _y ∈ Y, D := Finset.sum_le_sum fun y _ ↦ each y
    _ = _ := by simp

private theorem cubicColumn_budget {H J N a k α : ℝ} (hH : 1 ≤ H) (hJ : 1 ≤ J)
    (ha : 1 ≤ a) (hk : 1 ≤ k) (large : H ≤ a*N) (hN : 0 < N) (hα : 0 < α) :
    let X := H*J^3
    let V := k*X
    let e : ℝ := (3:ℝ)⁻¹
    1 + 2^e*V^(e-α)/N^e ≤ max 1 (2^e*(k*a)^e) * (1+J*X^(-α)) := by
  intro X V e
  have hX : 0 < X := zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hH (one_le_pow₀ hJ))
  have order : X ≤ V := le_mul_of_one_le_left hX.le hk
  have posV := hX.trans_le order
  have he : 0 ≤ e := by norm_num [e]
  have div : V/N ≤ k*a*J^3 := by
    apply (div_le_iff₀ hN).mpr
    calc V = k*H*J^3 := (mul_assoc ..).symm
         _ ≤ k*(a*N)*J^3 := by gcongr
         _ = _ := by ring
  have normalized : (V/N)^e ≤ (k*a)^e*J := by
    have h := Real.rpow_le_rpow (div_nonneg posV.le hN.le) div he
    rwa [Real.mul_rpow (by positivity : 0 ≤ k*a) (by positivity : 0 ≤ J^3),
      show (J^3)^e = J from Real.pow_rpow_inv_natCast (zero_le_one.trans hJ) (by decide : 3 ≠ 0)] at h
  let A := max 1 (2^e*(k*a)^e)
  have term : 2^e*V^(e-α)/N^e ≤ A*(J*X^(-α)) := calc
    _ = 2^e*((V/N)^e * V^(-α)) := by
      rw [Real.div_rpow posV.le hN.le, Real.rpow_sub posV, Real.rpow_neg posV.le]; ring
    _ ≤ 2^e*(((k*a)^e*J)*X^(-α)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul normalized (Real.rpow_le_rpow_of_nonpos hX order (neg_nonpos.mpr hα.le))
        (Real.rpow_nonneg posV.le _) (by positivity)
    _ = (2^e*(k*a)^e)*(J*X^(-α)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  calc 1 + _ ≤ A + A*(J*X^(-α)) := add_le_add (le_max_left ..) term
       _ = _ := by ring

/-- On all nonzero values in any finite subset of the original integral
box, the normalized first-column cost is O(X^η (X^(-α) + J⁻¹)),
where X = H(F) J³. The scalar is chosen before J or the subset. -/
theorem sectionCubic_firstColumnMoment (K : Type) [Field K] [NumberField K]
    (n : ℕ) (α η : ℝ) (hα : 0 < α) (small : α < 1/3) (hη : 0 < η) :
    ∃ C ≥ (1:ℝ), ∀ (F : Poly K (n+1)), F.IsHomogeneous 3 → F ≠ 0 →
      ∃ s : Kˣ, largeCoefficients ((s:K) • F) (C*coeffHeight F) ∧
        ∀ (J : ℝ), 1 ≤ J → ∀ S : Finset (Vec K (n+1)),
          (∀ x ∈ S, x ∈ integralBox K (n+1) J ∧ eval x F ≠ 0) →
          let X := coeffHeight F * J^3
          ∑ x ∈ S, (|Algebra.norm ℚ (eval x ((s:K) • F))|:ℝ)^(-α) ≤
            C * X^η * J^n * (1 + J * X^(-α)) := by
  classical
  obtain ⟨U, a, ha, heads, direction⟩ := sectionCubic_balancedDirection K n
  let r := finrank ℚ K
  let L := 1 + ∑ u ∈ U, ∑ i, ‖u i‖
  have hL : 1 ≤ L := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have directions (u) (hu : u ∈ U) (i) : HouseBound (u i:K) L := by
    refine ⟨isIntegral_intCast _, fun v ↦ ?_⟩
    rw [v.map_intCast]
    calc ‖u i‖ ≤ ∑ j, ‖u j‖ := Finset.single_le_sum (fun j _ ↦ norm_nonneg (u j)) (Finset.mem_univ i)
         _ ≤ ∑ w ∈ U, ∑ j, ‖w j‖ := Finset.single_le_sum (fun w _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg (w j)) hu
         _ ≤ L := le_add_of_nonneg_left zero_le_one
  let b := (((n+1+2).choose 3:ℝ)^r)
  let k := max 1 (b*a)
  let E := max 1 ((2:ℝ)^((3:ℝ)⁻¹) * (k*a)^((3:ℝ)⁻¹))
  let grid := ((3:ℝ)^r * (1+L)^r)^n
  let θ := η/2
  have ht : 0 < θ := by dsimp only [θ]; positivity
  have hk : 1 ≤ k := le_max_left ..
  have hE : 1 ≤ E := le_max_left ..
  have widen : 1 ≤ (1+L)^r := one_le_pow₀ (le_add_of_nonneg_right (zero_le_one.trans hL))
  obtain ⟨c, hc, count⟩ := polynomialNorm_negativeMoment K 3 (by decide) α θ hα
    (by simpa only [Nat.cast_ofNat, one_div] using small) ht
  let C := max a (grid*c*k^η*E)
  refine ⟨C, ha.trans (le_max_left ..), ?_⟩
  intro F hom nz
  obtain ⟨s, u, hu, coeff, large⟩ := direction F hom nz
  let P := (s:K) • F
  let w (i : Fin (n+1)) : K := u i
  let N : ℝ := |(Algebra.norm ℚ (eval w P):ℝ)|
  let H := coeffHeight F
  have hH : 1 ≤ H := Height.one_le_mulHeight _
  have hN : 0 < N := by
    by_contra! hn
    exact (zero_lt_one.trans_le hH).not_ge (large.trans (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans ha) hn))
  have lead : eval w P ≠ 0 := by rintro eq; simp [N, eq] at hN
  have head : w 0 = 1 := by simp [w, heads u hu]
  have hp : P.IsHomogeneous 3 := by simpa only [P, smul_eq_C_mul] using hom.C_mul (s:K)
  refine ⟨s, fun m hm ↦ ⟨(coeff m hm).1, fun v ↦ ((coeff m hm).2 v).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (Height.mulHeight_pos _).le)⟩, ?_⟩
  intro J hJ S inside X
  let R := J^((r:ℝ)⁻¹)
  let V := k*X
  let G := 1+J*X^(-α)
  let D := c*(V^θ*V^θ)*E*G
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le hH (one_le_pow₀ hJ)
  have hV : 1 ≤ V := one_le_mul_of_one_le_of_one_le hk hX
  have pX := zero_lt_one.trans_le hX
  have pV := zero_lt_one.trans_le hV
  have pJ := zero_lt_one.trans_le hJ
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (mul_nonneg hc.le (by positivity)) (zero_le_one.trans hE)) hG
  have window (x) (hx : x ∈ S) := cubicValue_relativeWidth hp
    (mul_nonneg (zero_le_one.trans ha) (zero_le_one.trans hH)) pJ.le coeff (inside x hx).1
  have bounded (x) (hx : x ∈ S) : integralWidth (eval x P) V := by
    obtain ⟨int, bound⟩ := window x hx
    refine ⟨int, fun v ↦ (bound v).trans ?_⟩
    change b*(a*H)*J^3 ≤ k*X
    rw [show b*(a*H)*J^3 = (b*a)*X by dsimp only [X,H]; ring]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) pX.le
  let T := (1+L)^r*J
  have width : 1 ≤ T := one_le_mul_of_one_le_of_one_le widen hJ
  have params := (rectangularIntegralGrid K (fun _ : Fin n ↦ T) (fun _ ↦ width)).1
  let Y := params.1.toFinset
  have covers (x) (hx : x ∈ S) : Fin.tail x - x 0 • Fin.tail w ∈ Y := by
    apply params.1.mem_toFinset.mpr
    intro i
    have entry (j) : HouseBound (x j) R :=
      houseBound_of_relativeWidth pJ.le ⟨(inside x hx).1.1 j, (inside x hx).1.2 j⟩
    have bound := ((entry i.succ).sub ((entry 0).mul (directions u hu i.succ))).relativeWidth
    change integralWidth _ ((R + R*L)^r) at bound
    rwa [show R+R*L = (1+L)*R by ring, mul_pow,
      show R^r = J from Real.rpow_inv_natCast_pow pJ.le finrank_pos.ne'] at bound
  have perLine (g : Polynomial K) (deg : g.natDegree = 3) (lc : g.leadingCoeff = eval w P) :
      (∑ᶠ t ∈ polynomialNormSublevel g V V, (|Algebra.norm ℚ (g.eval (t:K))|:ℝ)^(-α)) ≤ D := by
    have raw := count g V V deg hV hV
    rw [lc] at raw
    have num := cubicColumn_budget hH hJ ha hk large hN hα
    calc
      _ ≤ _ := raw
      _ ≤ c*V^θ*V^θ*(E*G) := mul_le_mul_of_nonneg_left num (by positivity)
      _ = D := by dsimp only [D]; ring
  have col := cubicColumn_lines hp w head lead hV (fun x hx ↦ (inside x hx).1.1 0)
    (fun x hx ↦ cubicValue_normWindow hV (bounded x hx) (by
      simpa only [P, smul_eq_C_mul, map_mul, eval_C] using mul_ne_zero s.ne_zero (inside x hx).2)) ht perLine Y covers
  have card : (Y.card:ℝ) ≤ grid*J^n := by
    simpa only [Y, ← Set.ncard_eq_toFinset_card, Fin.prod_const, T, grid, mul_pow, r, mul_assoc] using params.2
  have loss : V^θ * V^θ = k^η*X^η := by
    rw [← Real.rpow_add pV, show θ+θ = η by dsimp only [θ]; ring, Real.mul_rpow (zero_le_one.trans hk) pX.le]
  calc
    _ ≤ (Y.card:ℝ)*D := col
    _ ≤ (grid*J^n)*D := mul_le_mul_of_nonneg_right card hD
    _ = (grid*c*k^η*E)*X^η*J^n*G := by dsimp only [D]; rw [loss]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg pX.le _)) (pow_nonneg pJ.le _)) hG

end DimensionGrowth
