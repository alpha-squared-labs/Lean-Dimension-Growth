/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedTangentFrame
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.OrdinarySpaceQuartic
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! The ordinary quartic estimate in the original residue class. One
frame is used for every component and the constant is fixed before the
prime, the cubic, the lift and the quartic. -/

@[expose] public noncomputable section
open Filter NumberField Module Matrix MvPolynomial
open scoped BigOperators
namespace DimensionGrowth

/-- Points in the original integral box at the indicated affine residue. -/
def residueZeroBox {K k : Type} [Field K] [NumberField K] [Field k] {n : ℕ}
    (red : 𝓞 K →+* k) (f : Poly (𝓞 K) n) (a : Vec (𝓞 K) n) (B : ℝ) : Set (Vec K n) :=
  (fun t : Vec (𝓞 K) n ↦ fun i ↦ (t i:K)) '' {x | eval x f = 0 ∧
    (∀ i, red (x i) = red (a i)) ∧ ∀ i, integralWidth (x i:K) B}

def TangentResidueFrame.toOriginal {K k : Type} [Field K] [NumberField K] [Field k]
    {red : 𝓞 K →+* k} {f : Poly (𝓞 K) 3} {a : Vec (𝓞 K) 3} (F : TangentResidueFrame red f a)
    (z : Vec K 3) : Vec K 3 := fun i ↦ (a i:K) + F.ρ*((F.A.map (algebraMap (𝓞 K) K)) *ᵥ z) i

theorem TangentResidueFrame.toOriginal_injective {K k : Type} [Field K] [NumberField K] [Field k]
    {red : 𝓞 K →+* k} {f : Poly (𝓞 K) 3} {a : Vec (𝓞 K) 3} (F : TangentResidueFrame red f a) :
    Function.Injective F.toOriginal := fun _ _ e ↦ F.injective
      (funext fun i ↦ mul_left_cancel₀ F.nz (add_left_cancel (congrFun e i)))

/-- Move a component estimate back to the original height box. There is
no fibre or index loss in this change of coordinates. -/
theorem TangentResidueFrame.originalCount {K k : Type} [Field K] [NumberField K] [Field k]
    {red : 𝓞 K →+* k} {f : Poly (𝓞 K) 3} {a : Vec (𝓞 K) 3} (F : TangentResidueFrame red f a)
    {B T N : ℝ} (cover : ∀ x : Vec (𝓞 K) 3, eval x f = 0 → (∀ i, red (x i) = red (a i)) →
      (∀ i, integralWidth (x i:K) B) → ∃ z : Vec (𝓞 K) 3,
        (∀ i, (x i:K) = (a i:K)+F.ρ*((F.A *ᵥ z) i:K)) ∧ ∀ i, integralWidth (z i:K) T)
    (V : Set (Vec K 3)) (count : CardBound (integralBox K 3 T ∩ V) N) :
    CardBound (residueZeroBox red f a B ∩ F.toOriginal '' V) N := by
  have image : CardBound (F.toOriginal '' (integralBox K 3 T ∩ V)) N :=
    ⟨count.1.image _,(Nat.cast_le.mpr (Set.ncard_image_le count.1)).trans count.2⟩
  apply image.subset
  rintro _ ⟨⟨x,⟨on,cl,wx⟩,rfl⟩,⟨t,ht,he⟩⟩
  obtain ⟨z,coords,wz⟩ := cover x on cl wx
  let ι := algebraMap (𝓞 K) K
  have eq : F.toOriginal (ι ∘ z) = fun i ↦ (x i:K) := by
    funext i
    change _ + _ * _ = _
    rw [← (ι.map_mulVec F.A z i)]
    exact (coords i).symm
  exact ⟨ι ∘ z,⟨⟨fun i ↦ (z i).property,fun i ↦ (wz i).2⟩,F.toOriginal_injective (he.trans eq.symm) ▸ ht⟩,eq⟩

theorem retainedFrame_scales {B P ζ : ℝ} (hB : 0 < B) (lo : B^(9/22:ℝ) ≤ P)
    (hi : P ≤ 2*B^(9/22:ℝ)) :
    let Y := B^(3/22-ζ)
    B/(P*Y) ≤ B^(5/11+ζ) ∧ P/Y^2 ≤ 2*P^(1/3:ℝ)*B^(2*ζ) := by
  intro Y
  have px := Real.rpow_pos_of_pos hB (9/22)
  have py : 0 < Y := Real.rpow_pos_of_pos hB _
  refine ⟨(div_le_iff₀ (mul_pos (px.trans_le lo) py)).mpr ?_, (div_le_iff₀ (sq_pos_of_pos py)).mpr ?_⟩
  · calc
      B = B^(5/11+ζ)*(B^(9/22:ℝ)*Y) := by
        dsimp only [Y]; rw [← Real.rpow_add hB,← Real.rpow_add hB]; norm_num [show 5/11+ζ+(9/22+(3/22-ζ))=(1:ℝ) by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right lo py.le) (Real.rpow_nonneg hB.le _)
  · have term : B^(9/22:ℝ) = ((B^(9/22:ℝ))^(1/3:ℝ))*B^(2*ζ)*Y^2 := by
      dsimp only [Y]
      rw [← Real.rpow_mul hB.le,← Real.rpow_mul_natCast hB.le,← Real.rpow_add hB,← Real.rpow_add hB]
      congr 1; push_cast; ring
    calc
      P ≤ 2*B^(9/22:ℝ) := hi
      _ = (2*(B^(9/22:ℝ))^(1/3:ℝ)*B^(2*ζ))*Y^2 := (congrArg (2*·) term).trans (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow px.le lo (by norm_num : 0 ≤ (1/3:ℝ))) (by norm_num))
        (Real.rpow_nonneg hB.le _)) (sq_nonneg _)

/-- The ordinary point and retained-prime data determine a tangent residue frame. The estimate
counts original integral points on each geometrically integral quartic contained in the cubic in
that frame. -/
theorem retainedOrdinaryQuartic_count (bounds : Claim.otherPrimesGain) (K : Type) [Field K] [NumberField K]
    (η ζ : ℝ) (hη : 0 < η) (hζ : 0 ≤ ζ) (loss : 2*ζ ≤ 3/44) :
    ∃ C ≥ (1:ℝ), ∀ᶠ B : ℝ in atTop, ∀ (k : Type) [Field k] [Fintype k] (red : 𝓞 K →+* k),
    Function.Surjective red → (Fintype.card k).Prime →
    let P := ((RingHom.ker red).absNorm:ℝ)
    B^(9/22:ℝ) ≤ P → P ≤ 2*B^(9/22:ℝ) → ∀ (f : Poly (𝓞 K) 3) (a : Vec (𝓞 K) 3),
    f.totalDegree ≤ 3 → eval a f = 0 → (∀ i, integralWidth (a i:K) B) →
    let l := fun i ↦ red (eval a (pderiv i f))
    l ≠ 0 → (∀ y : Vec (𝓞 K) 3, l ⬝ᵥ (red ∘ y) = 0 →
      (∀ i, integralWidth (y i:K) (B^(3/22-ζ))) → y = 0) →
    (let ι := (algebraMap k (Alg k)).comp red
     ∀ v : Vec (Alg k) 3, v ≠ 0 → ∃ t : Alg k, eval (t • v + ι ∘ a) (map ι f) ≠ 0) →
    ∃ F : TangentResidueFrame red f a, ∀ I : Ideal (Poly K 4),
      IsProjectiveIdeal I → primeGeometric I → DimDegree I 1 4 → X 0 ∉ I →
      scaledCubicPullback F.A F.ρ (affineTranslate a f) ∈ I →
      CardBound (residueZeroBox red f a B ∩ F.toOriginal '' {z | Fin.cons 1 z ∈ zeroLocus K I})
        (C*B^(31/352+ζ/4+η)) := by
  obtain ⟨D,hD,frame⟩ := retainedTangent_frame K
  have h2 : 1 ≤ 2*D := by linarith
  obtain ⟨m,C,_,hC,quartic⟩ := ordinaryQuartic_component bounds K (2*D) η ζ h2 hη hζ loss
  have grows := tendsto_rpow_atTop (by norm_num : 0 < (9/22:ℝ))
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),grows.eventually_gt_atTop (max D (max 5 (m:ℝ))),quartic] with B hB large count
  intro k _ _ red sur hp P lo hi f a deg on wa l smooth short ordinary
  have bp := zero_lt_one.trans_le hB
  let Y := B^(3/22-ζ)
  have py : 0 < Y := Real.rpow_pos_of_pos bp _
  have pp := (Real.rpow_pos_of_pos bp (9/22)).trans_le lo
  have cast : P = Fintype.card k := by
    change ((RingHom.ker red).absNorm:ℝ) = _
    exact_mod_cast (RingHom.ker red).absNorm_eq_natCard.trans
      ((Nat.card_congr (RingHom.quotientKerEquivOfSurjective sur).toEquiv).trans Nat.card_eq_fintype_card)
  have char : ringChar k = Fintype.card k := ringChar.eq_iff.mpr
    ((CharP.charP_iff_prime_eq_zero hp).mpr (Nat.cast_card_eq_zero k))
  obtain ⟨F,arch,cover⟩ := frame k red sur hp (((le_max_left ..).trans_lt large).trans_le lo) f a Y py on smooth short
  let T := max 1 (D*B/(P*Y))
  have scales := retainedFrame_scales bp lo hi (ζ := ζ)
  have wt : T ≤ (2*D)*B^(5/11+ζ) := by
    apply max_le (one_le_mul_of_one_le_of_one_le h2 (Real.one_le_rpow hB (by linarith)))
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left scales.1 (zero_le_one.trans hD)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg bp.le _))
  have ma : D*(P/Y^2) ≤ (2*D)*P^(1/3:ℝ)*B^(2*ζ) :=
    (mul_le_mul_of_nonneg_left scales.2 (zero_le_one.trans hD)).trans_eq (by ring)
  have prime : B^(9/22:ℝ) ≤ (2*D)*P := lo.trans (le_mul_of_one_le_left pp.le h2)
  have characteristic : max 5 m < Fintype.card k := by
    have realBound : max (5:ℝ) (m:ℝ) < (Fintype.card k:ℝ) := cast ▸ ((le_max_right ..).trans_lt large).trans_le lo
    exact_mod_cast realBound
  refine ⟨F,fun I hiI geom dim affine component ↦ ?_⟩
  have bound := count T (le_max_left ..) wt I hiI geom dim affine k red sur
    (char ▸ (le_max_left ..).trans_lt characteristic)
    (char ▸ (le_max_right ..).trans characteristic.le)
    F.π F.b F.ρ F.ram F.simple F.unit F.scale f a F.A deg on ordinary F.tangent component
    F.injective F.row₁ F.row₂ F.minor F.U F.upper prime (arch.trans ((mul_div_assoc ..).le.trans ma))
  apply F.originalCount (T := T) _ _ bound
  intro x fx same wx
  obtain ⟨z,coord,w⟩ := cover B bp.le wa x fx same wx
  exact ⟨z,coord,fun i ↦ ⟨(z i).property,fun v ↦ ((w i).2 v).trans (le_max_right ..)⟩⟩

end DimensionGrowth
