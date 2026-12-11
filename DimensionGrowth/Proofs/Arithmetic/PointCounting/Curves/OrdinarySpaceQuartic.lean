/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.OrdinaryCurveBoxProjection
public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.OrdinaryTaylorExpansion
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.OrdinaryQuarticCount

/-! Count a quartic component in the global scaled lattice of an ordinary
class. The finite prime, the plane equation, and the projection on which
the rational heights are retained are all chosen for the same curve. -/

public noncomputable section
open Filter NumberField Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The archimedean product in the strong coefficient-height cutoff is at most a fixed multiple of P^(1/2)
on its prime scale. This leaves enough height for the quartic estimate
after retaining one half of the logarithmic height. -/
theorem ordinaryQuartic_frameScale {P B D A ζ : ℝ} (hP : 1 ≤ P) (hB : 1 ≤ B) (hD : 1 ≤ D)
    (prime : B^(9/22:ℝ) ≤ D*P) (loss : 2*ζ ≤ 3/44)
    (arch : A ≤ D*P^(1/3:ℝ)*B^(2*ζ)) : A ≤ D^2*P^(1/2:ℝ) := by
  have bp := zero_lt_one.trans_le hB
  have pp := zero_lt_one.trans_le hP
  have dp := zero_lt_one.trans_le hD
  have power : B^(2*ζ) ≤ D*P^(1/6:ℝ) := calc
    _ ≤ B^(3/44:ℝ) := Real.rpow_le_rpow_of_exponent_le hB loss
    _ = (B^(9/22:ℝ))^(1/6:ℝ) := by rw [← Real.rpow_mul bp.le]; norm_num
    _ ≤ (D*P)^(1/6:ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg bp.le _) prime (by norm_num)
    _ ≤ D*P^(1/6:ℝ) := by
      rw [Real.mul_rpow dp.le pp.le]
      have small : D^(1/6:ℝ) ≤ D := by
        simpa using (Real.rpow_le_rpow_of_exponent_le hD (by norm_num : (1/6:ℝ) ≤ 1))
      exact mul_le_mul_of_nonneg_right small (Real.rpow_nonneg pp.le _)
  calc
    A ≤ D*P^(1/3:ℝ)*(D*P^(1/6:ℝ)) := arch.trans (mul_le_mul_of_nonneg_left power (by positivity))
    _ = D^2*(P^(1/3:ℝ)*P^(1/6:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add pp]; norm_num

/-- On a globally framed quartic component, the only upstream counting
input is the other-prime determinant estimate. The matrix A is the one in
the translated Taylor equation and in the archimedean product. Coordinates
are ordered so that the indicated minor is a unit. -/
theorem ordinaryQuartic_spaceBox (bounds : Claim.otherPrimesGain) (K : Type) [Field K] [NumberField K]
    (a D η : ℝ) (ha : 1 ≤ a) (hD : 1 ≤ D) (hη : 0 < η) :
    ∃ (m : ℕ) (C₀ : ℝ), 0 < m ∧ 1 ≤ C₀ ∧ ∀ᶠ B : ℝ in atTop, ∀ T : ℝ, 1 ≤ T → T ≤ B^a →
    ∀ (I : Ideal (Poly K 4)), IsProjectiveIdeal I → primeGeometric I → DimDegree I 1 4 → X 0 ∉ I →
    ∀ (k : Type) [Field k] [Fintype k] (red : Integers K →+* k), Function.Surjective red →
    5 < ringChar k → m ≤ ringChar k → ∀ (π b : Integers K) (ρ : K),
    red π = 0 → π ∉ (RingHom.ker red)^2 → red b ≠ 0 → (b:K)*ρ = π →
    ∀ (A : Matrix (Fin 3) (Fin 3) (Integers K)) (l q c : Poly (Integers K) 3),
    l.IsHomogeneous 1 → q.IsHomogeneous 2 → c.IsHomogeneous 3 →
    (∀ y : Vec (Alg k) 3, eval y (geometric (map red l)) = 0 →
      eval y (geometric (map red q)) = 0 → eval y (geometric (map red c)) = 0 → y = 0) →
    map red (scaledTail A l) = 0 → scaledTaylorEquation A ρ l q c ∈ I →
    Function.Injective (A.map (algebraMap (Integers K) K)).mulVec →
    ∀ (i j : Fin 3), red (boundaryFrame A i j).det ≠ 0 → ∀ U : InfinitePlace K → ℝ,
    (∀ v i j, v (A i j:K) ≤ U v) →
    let P := ((RingHom.ker red).absNorm:ℝ)
    3^(finrank ℚ K)*(∏ v, (U v)^v.mult) ≤ D*P^(1/2:ℝ) →
    CardBound {z ∈ integralBox K 3 T | Fin.cons 1 z ∈ zeroLocus K I}
      (C₀*B^η*max 1 (T^(1/4:ℝ)*P^(-1/16:ℝ))) := by
  obtain ⟨m,retain,hm,_,choose⟩ := ordinaryCurve_boxProjection K 4 (by decide) D (1/2) hD (by norm_num) (by norm_num)
  let S := max (a+1) retain
  have s1 : 1 ≤ S := (by linarith : 1 ≤ a+1).trans (le_max_left ..)
  obtain ⟨F,hF,plane⟩ := ordinaryQuartic_pointCount bounds K S η s1 hη
  let N := ((m:ℝ)+1)^finrank ℚ K
  have n1 : 1 ≤ N := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m] : 1 ≤ (m:ℝ)+1)
  refine ⟨m,4*F*N,hm,by nlinarith [one_le_mul_of_one_le_of_one_le hF n1],?_⟩
  filter_upwards [eventually_ge_atTop N,plane] with B large count
  intro T one cap I hi geom curve affine k _ _ red sur ch char π b ρ zero simple ub scale A l q c hl hq hc
    ordinary tangent eq inj i j minor U upper P arch
  have hB := n1.trans large
  let φ := algebraMap (Integers K) K
  obtain ⟨g,dg,irr,nz,project,alternative,_⟩ := choose I hi geom curve affine k red sur ch char π b ρ zero simple ub scale
    A l q c hl hq hc ordinary tangent eq inj i j minor U upper arch
  have wide : 1 ≤ N*T := one_le_mul_of_one_le_of_one_le n1 one
  have size : N*T ≤ B^S := calc
    _ ≤ B*(B^a) := mul_le_mul large cap (zero_le_one.trans one) (zero_le_one.trans hB)
    _ = B^(a+1) := by rw [Real.rpow_add_one (ne_of_gt (zero_lt_one.trans_le hB))]; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hB (le_max_left ..)
  have imageCount := count g (N*T) wide size dg irr k red sur
  have bound : CardBound (zeroBox (map φ g) (N*T)) (F*B^η*max 1 ((N*T)^(1/4:ℝ)*P^(-1/16:ℝ))) := by
    apply imageCount
    rcases alternative with drop | ⟨degree,chart,heights,_⟩
    · exact Or.inl ⟨nz,drop⟩
    · refine Or.inr ⟨degree,chart,fun x root ↦ ?_⟩
      have height := heights x root
      norm_num only [show (1/2:ℝ)*(1-1/2) = 1/4 by norm_num] at height
      exact height.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Height.mulHeight₁_pos x).le)
  obtain ⟨fin,original⟩ := project T one
  have dilation : max 1 ((N*T)^(1/4:ℝ)*P^(-1/16:ℝ)) ≤ N*max 1 (T^(1/4:ℝ)*P^(-1/16:ℝ)) := by
    apply max_le (one_le_mul_of_one_le_of_one_le n1 (le_max_left ..))
    rw [Real.mul_rpow (zero_le_one.trans n1) (zero_le_one.trans one),mul_assoc]
    exact mul_le_mul (by simpa using Real.rpow_le_rpow_of_exponent_le n1 (by norm_num : (1/4:ℝ) ≤ 1))
      (le_max_right ..) (by positivity) (zero_le_one.trans n1)
  refine ⟨fin,?_⟩
  calc
    _ ≤ (4:ℝ)*((zeroBox (map φ g) (N*T)).ncard:ℝ) := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr original
    _ ≤ 4*(F*B^η*(N*max 1 (T^(1/4:ℝ)*P^(-1/16:ℝ)))) := by
      gcongr
      exact bound.2.trans (mul_le_mul_of_nonneg_left dilation (by positivity))
    _ = _ := by ring

/-- The quartic row at the scales in the strong coefficient-height cutoff, starting with the original cubic,
an actual integral centre, its ordinary reduction and the projective
pullback containing the component. The size of the curve equation is
unrestricted and the implicit constant is fixed before the prime and the
equations. -/
theorem ordinaryQuartic_component (bounds : Claim.otherPrimesGain) (K : Type) [Field K] [NumberField K]
    (D η ζ : ℝ) (hD : 1 ≤ D) (hη : 0 < η) (hζ : 0 ≤ ζ) (loss : 2*ζ ≤ 3/44) :
    ∃ (m : ℕ) (C₀ : ℝ), 0 < m ∧ 1 ≤ C₀ ∧ ∀ᶠ B : ℝ in atTop, ∀ T : ℝ, 1 ≤ T →
    T ≤ D*B^(5/11+ζ) →
    ∀ (I : Ideal (Poly K 4)), IsProjectiveIdeal I → primeGeometric I → DimDegree I 1 4 → X 0 ∉ I →
    ∀ (k : Type) [Field k] [Fintype k] (red : Integers K →+* k), Function.Surjective red →
    5 < ringChar k → m ≤ ringChar k → ∀ (π b : Integers K) (ρ : K),
    red π = 0 → π ∉ (RingHom.ker red)^2 → red b ≠ 0 → (b:K)*ρ = π →
    ∀ (f : Poly (Integers K) 3) (a : Vec (Integers K) 3) (A : Matrix (Fin 3) (Fin 3) (Integers K)),
    f.totalDegree ≤ 3 → eval a f = 0 →
    (let ι := (algebraMap k (Alg k)).comp red
     ∀ v : Vec (Alg k) 3, v ≠ 0 → ∃ t : Alg k, eval (t • v + ι ∘ a) (map ι f) ≠ 0) →
    (fun i ↦ red (eval a (pderiv i f))) ᵥ* A.map red = 0 →
    scaledCubicPullback A ρ (affineTranslate a f) ∈ I →
    Function.Injective (A.map (algebraMap (Integers K) K)).mulVec →
    ∀ (i j : Fin 3), red (boundaryFrame A i j).det ≠ 0 → ∀ U : InfinitePlace K → ℝ,
    (∀ v i j, v (A i j:K) ≤ U v) →
    let P := ((RingHom.ker red).absNorm:ℝ)
    B^(9/22:ℝ) ≤ D*P → 3^(finrank ℚ K)*(∏ v, (U v)^v.mult) ≤ D*P^(1/3:ℝ)*B^(2*ζ) →
    CardBound {z ∈ integralBox K 3 T | Fin.cons 1 z ∈ zeroLocus K I}
      (C₀*B^(31/352+ζ/4+η)) := by
  obtain ⟨m,F,hm,hF,count⟩ := ordinaryQuartic_spaceBox bounds K 2 (D^2) η (by norm_num)
    (one_le_pow₀ hD) hη
  refine ⟨m,F*D,hm,one_le_mul_of_one_le_of_one_le hF hD,?_⟩
  filter_upwards [eventually_ge_atTop D,count] with B large localCount
  intro T one width I hi geom curve affine k _ _ red sur ch char π b ρ zero simple ub scale f a A degree on
    ordinary tangent component inj i j minor U upper P prime arch
  have hB := hD.trans large
  have wt : T ≤ B^(2:ℝ) := calc
    T ≤ D*B^(5/11+ζ) := width
    _ ≤ B*B := mul_le_mul large (by simpa using
      (Real.rpow_le_rpow_of_exponent_le hB (by linarith : 5/11+ζ ≤ 1))) (by positivity) (zero_le_one.trans hB)
    _ = _ := by norm_num [pow_two]
  let g := affineTranslate a f
  have nπ : π ≠ 0 := fun z ↦ simple (z ▸ (RingHom.ker red ^ 2).zero_mem)
  have nρ : ρ ≠ 0 := fun h ↦ nπ (by simpa [h] using scale.symm)
  let p₀ := RingHom.ker red
  let : p₀.IsMaximal := RingHom.ker_isMaximal_of_surjective red sur
  have pn : 1 ≤ P := by
    change (1:ℝ) ≤ (p₀.absNorm:ℝ)
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (NeZero.ne p₀)))
  have bound := localCount T one wt I hi geom curve affine k red sur ch char π b ρ zero simple ub scale
    A (homogeneousComponent 1 g) (homogeneousComponent 2 g) (homogeneousComponent 3 g)
    (homogeneousComponent_mem 1 g) (homogeneousComponent_mem 2 g) (homogeneousComponent_mem 3 g)
    (ordinaryTaylor_noCommon red f a degree on ordinary) (scaledTaylor_tangent red A f a tangent)
    (scaledTaylor_mem_of_pullback I A ρ nρ f a degree on component) inj i j minor U upper
    (ordinaryQuartic_frameScale pn hB hD prime loss arch)
  apply bound.weaken
  calc
    _ ≤ F*B^η*(D*B^(31/352+ζ/4)) := mul_le_mul_of_nonneg_left
      (ordinaryQuartic_scales hB hD hζ (zero_le_one.trans one) width prime) (by positivity)
    _ = _ := by rw [Real.rpow_add (zero_lt_one.trans_le hB) (31/352+ζ/4) η]; ring

end DimensionGrowth
