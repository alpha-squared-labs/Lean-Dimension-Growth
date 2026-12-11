/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointComparisonMinor
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointIntegralFactors

/-! One bounded ground exception for the common pivot and the comparison
of both actual conjugates in the exceptional quadratic orbit. -/

public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth
open EndpointComparison

/-- In a two-member number-field orbit the same balanced equation and
integral rows control the reduced mask and a unit two-by-two comparison.
Both the equation and the exceptional ideal have polynomial width in the
original fully effective cubic. -/
theorem quadricEndpoint_splitFactorReduction (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C E : ℝ, 0 < C ∧ 0 < E ∧ ∀ {F : Poly K n}, F.IsHomogeneous 3 → F ≠ 0 →
      effective F = n → singularCodim F 3 → quadricSpan F →
    ∀ {A S : Submodule (Alg K) (Vec (Alg K) n)} {H : Submodule K (Vec K n)},
      normalFlag (geometric F) A S (baseSpace H) 4 → finrank (Alg K) S + 3 = n →
      finrank (Alg K) A = 3 → ∀ J : Submodule (Alg K) (Vec (Alg K) n),
      finrank (Alg K) J + 1 = n → J ≠ baseSpace H →
      (∀ a ∈ A, ∀ x ∈ J, eval x (polar (geometric F) a) = 0) →
      let T := Set.range (fun σ : Alg K ≃ₐ[K] Alg K ↦ geometricPlaneAction n σ J)
      T.ncard = 2 →
      let W := C * coeffHeight F ^ E
      ∃ (Q : Poly (𝓞 K) n) (b : 𝓞 K) (h : Fin 2 → Vec (𝓞 (Alg K)) n)
        (e : Fin 2 ≃ T) (i j : Fin n),
        let bad := b * discriminant Q i j
        bad ≠ 0 ∧ ((Ideal.span {bad}).absNorm : ℝ) ≤ W ∧
        Q.IsHomogeneous 2 ∧ Q.totalDegree = 2 ∧ largeCoefficients (map (algebraMap (𝓞 K) K) Q) W ∧
        (∀ a, h a i = algebraMap (𝓞 K) (𝓞 (Alg K)) b) ∧
        (∀ a x, x ∈ (e a).val ↔ (fun t ↦ (h a t : Alg K)) ⬝ᵥ x = 0) ∧
        quadricEndpointOpen (geometric F) A (baseSpace H) 4 =
          {x | x ∉ baseSpace H ∧ eval x (geometric (map (algebraMap (𝓞 K) K) Q)) ≠ 0} ∧
        ∀ (k : Type) [Field k] [Fintype k] (φ : 𝓞 K →+* k), ∃ ρ : 𝓞 (Alg K) →+* Alg k,
          ρ.comp (algebraMap (𝓞 K) (𝓞 (Alg K))) = (algebraMap k (Alg k)).comp φ ∧
          (φ bad ≠ 0 → let r := fun a t ↦ ρ (h a t)
            (r 0 i * r 1 j - r 1 i * r 0 j ≠ 0) ∧
            (dotProductEquiv (Alg k) (Fin n) (r 0)).ker ≠ (dotProductEquiv (Alg k) (Fin n) (r 1)).ker ∧
            ∀ x : Vec (Alg k) n, eval x (geometric (map φ Q)) ≠ 0 ↔ ∀ a, r a ⬝ᵥ x ≠ 0) := by
  obtain ⟨c,one,orbit⟩ := quadricEndpoint_integralOrbitEquation K
  obtain ⟨B,E,bp,ep,height⟩ := quadricEndpointOrbit_height K n
  obtain ⟨a,_,norm⟩ := discriminant_norm K n
  let C₀ := max 2 (c*B)
  have cpos : 0<C₀ := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left ..)
  refine ⟨C₀^(a+1),E*(a+1),pow_pos cpos _,mul_pos ep (by positivity),?_⟩
  intro F hom fn full cod quad A S H flag width rad J jd off factor T two W
  obtain ⟨_,small,D,Q,u,w,e,i,pivot,kernel,eq,hq,deg,model,size,mask⟩ :=
    orbit hom full flag width rad J jd off factor
  let f : Fin 2 ≃ Fin T.ncard := finCongr two.symm
  let w' (t : Fin 2) := w (f t)
  let e' := f.trans e
  have pv (t) : w' t i = 1 := pivot _
  have ker (t x) : x ∈ (e' t).val ↔ w' t ⬝ᵥ x = 0 := kernel _ _
  have hd := height hom fn full cod quad flag width rad J factor small D w e i pivot kernel eq
  let V := C₀ * coeffHeight F^E
  have positive : 1 ≤ coeffHeight F^E := Real.one_le_rpow (Height.one_le_mulHeight _) ep.le
  have big : 2 ≤ V := (le_max_left ..).trans (le_mul_of_one_le_right cpos.le positive)
  have cost : c * coeffHeight D ≤ V := ((mul_le_mul_of_nonneg_left hd (zero_le_one.trans one)).trans_eq
    (mul_assoc ..).symm).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (Height.mulHeight_pos _).le _))
  have cap : V^(a+1) = W := by
    rw [show V=_ from rfl,mul_pow]
    change _ = C₀^(a+1)*coeffHeight F^(E*((a:ℝ)+1))
    rw [←Nat.cast_one (R:=ℝ),←Nat.cast_add,Real.rpow_mul_natCast (show 0≤coeffHeight F from (Height.mulHeight_pos _).le)]
  have extend : V ≤ W := (le_self_pow₀ (by linarith) (Nat.succ_ne_zero a)).trans_eq cap
  have sz : largeCoefficients (map (algebraMap (𝓞 K) K) Q) V := by
    rw [model];intro d h;exact ⟨(size d h).1,fun v ↦ ((size d h).2 v).trans cost⟩
  let ι := algebraMap (𝓞 K) (Alg K)
  have over : map ι Q = C (algebraMap K (Alg K) u.val) * ∏ t, linForm (w' t) := by
    rw [show ι = _ from IsScalarTower.algebraMap_eq (𝓞 K) K (Alg K),←MvPolynomial.map_map,model,
      smul_eq_C_mul,map_mul,map_C,←show geometric D = ∏ t, linForm (w' t) from eq.trans (f.prod_comp _).symm]
    rfl
  have qhom : Q.IsHomogeneous 2 := two ▸ hq
  have qdeg : Q.totalDegree = 2 := deg.trans two
  obtain ⟨b,h,bs,bnz,bn,entries,reduce⟩ := integralOrbitFactors Q qhom (by decide) w' i pv u V
    (by linarith) sz over
  have scal : ι b = algebraMap K (Alg K) u.val := congrArg (algebraMap K (Alg K)) bs
  have scalarNZ : ι b ≠ 0 := scal ▸ (map_ne_zero _).mpr u.ne_zero
  have actual : map ι Q = C (ι b) * (linForm (w' 0) * linForm (w' 1)) := by
    rw [scal,over,Fin.prod_univ_two]
  have different : w' 0 ≠ w' 1 := by
    intro same
    have planes : (e' 0).val = (e' 1).val := by ext x; rw [ker,ker,same]
    exact (by decide : (0:Fin 2) ≠ 1) (e'.injective (Subtype.ext planes))
  obtain ⟨j,diff⟩ : ∃ j, w' 0 j ≠ w' 1 j := by contrapose! different;exact funext different
  let δ := discriminant Q i j
  have deq : ι δ = (ι b * (w' 1 j - w' 0 j))^2 := by
    rw [show ι δ = _ from discriminant_map ι Q i j,actual,discriminant_product,pv,pv,one_mul,one_mul]
  have dn : δ ≠ 0 := fun z ↦ (pow_ne_zero 2 (mul_ne_zero scalarNZ (sub_ne_zero.mpr diff.symm)))
    (deq.symm.trans ((congrArg ι z).trans ι.map_zero))
  have id : algebraMap (𝓞 K) (𝓞 (Alg K)) δ = (h 0 j - h 1 j)^2 := by
    apply RingOfIntegers.ext
    change ι δ = ((h 0 j : Alg K) - (h 1 j : Alg K))^2
    rw [deq,entries,entries];change _ = (ι b*w' 0 j - ι b*w' 1 j)^2;ring
  have p (t) : h t i = algebraMap (𝓞 K) (𝓞 (Alg K)) b := by
    apply RingOfIntegers.ext
    rw [entries,pv,mul_one];rfl
  refine ⟨Q,b,h,e',i,j,mul_ne_zero bnz dn,?_,qhom,qdeg,?_,p,?_,mask,?_⟩
  · have nd := norm Q V big qdeg.le sz i j
    rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul]
    exact ((mul_le_mul bn nd (by positivity) (by linarith)).trans_eq (pow_succ' V a).symm).trans_eq cap
  · intro d ht;exact ⟨(sz d ht).1,fun v ↦ ((sz d ht).2 v).trans extend⟩
  · intro t x
    rw [ker,show (fun j ↦ (h t j : Alg K)) = ι b • w' t from funext (entries t),smul_dotProduct,smul_eq_mul]
    simp [scalarNZ]
  · intro k _ _ φ
    obtain ⟨ρ,compat⟩ := endpointResidueLift φ
    refine ⟨ρ,compat,fun good ↦ ?_⟩
    obtain ⟨minor,apart⟩ := separatedReduction Q b h i j p id k φ ρ compat good
    exact ⟨minor,apart,reduce k φ ρ compat (left_ne_zero_of_mul (map_mul φ b δ ▸ good))⟩

end DimensionGrowth
