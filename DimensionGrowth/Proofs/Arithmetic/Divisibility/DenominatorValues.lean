/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles
public import DimensionGrowth.Proofs.Arithmetic.Divisibility.IntegralDivisors
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHeights

/-! Count the possible values of the linear factor belonging to one
geometric pole. Each pole can be counted in its own field of definition. -/

@[expose] public noncomputable section
open NumberField MvPolynomial
open scoped BigOperators

namespace DimensionGrowth

def poleLinearValue {K : Type} [Field K] [NumberField K] (p : Point (Alg K) 2)
    (z : Fin 2 → 𝓞 K) : Alg K :=
  algebraMap (𝓞 K) (Alg K) (z 0) * p.rep 1 - algebraMap (𝓞 K) (Alg K) (z 1) * p.rep 0

private theorem evalThrough {R S E : Type*} [CommRing R] [CommRing S] [CommRing E]
    (ι : R →+* S) (κ : S →+* E) {n : ℕ} (u : Fin n → S) (G : Poly R n) :
    κ (eval u (MvPolynomial.map ι G)) = eval (κ ∘ u) (MvPolynomial.map (κ.comp ι) G) := by
  rw [map_eval,map_map]

theorem span_absNorm_le_of_house {L : Type} [Field L] [NumberField L] {D : ℕ}
    (hD : Module.finrank ℚ L ≤ D) (m : 𝓞 L) {T : ℝ} (hT : 1 ≤ T)
    (hm : ∀ w : InfinitePlace L, w (m : L) ≤ T) : ((Ideal.span {m}).absNorm : ℝ) ≤ T^D := by
  rw [absNorm_span_eq_abs_fieldNorm, ← InfinitePlace.prod_eq_abs_norm]
  calc
    _ ≤ ∏ w : InfinitePlace L, T^w.mult := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      (fun w _ ↦ pow_le_pow_left₀ (apply_nonneg ..) (hm w) _)
    _ ≤ _ := by rw [Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq]; exact pow_le_pow_right₀ hT hD

/-- Bound the number of values of a single linear factor. H bounds all
coefficients, R bounds the balanced parameter coordinates, and m is a
fixed positive integer in their content. T bounds the house both of the
linear factor and of the fixed nonzero element it divides. -/
theorem binaryPoleValues (K : Type) [Field K] [NumberField K] (e : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F G : Poly (𝓞 K) 2) (p : Point (Alg K) 2) (m : ℕ) (H R T : ℝ),
      F ≠ 0 → F.IsHomogeneous e → G.IsHomogeneous e → aeval p.rep F = 0 → aeval p.rep G ≠ 0 →
      m ≠ 0 → 1 ≤ H → 0 ≤ R → 2 ≤ T →
      (∀ d (v : InfinitePlace K), v (F.coeff d : K) ≤ H) →
      (∀ d (v : InfinitePlace K), v (G.coeff d : K) ≤ H) →
      4*R*H ≤ T → ((2+e-1).choose e : ℝ)*H*(2*H)^e*(m:ℝ)^(2*e) ≤ T →
      ∃ S : Set (Alg K), CardBound S (C*T^ε) ∧ ∀ z : Fin 2 → 𝓞 K,
        (∀ i (v : InfinitePlace K), v (z i : K) ≤ R) →
        (m : 𝓞 K) ∈ Ideal.span (Set.range z) → eval z F ∣ eval z G → poleLinearValue p z ∈ S := by
  classical
  let D := Module.finrank ℚ K * (e+1)
  obtain ⟨C,hC,count⟩ := boundedElementDivisors D D hε
  refine ⟨C,hC,?_⟩
  intro F G p m H R T hF homF homG root numerator hm hH hR hT sizeF sizeG hlin hval
  obtain ⟨L,finite,deg,u,⟨a,ha,coord⟩,sizeU⟩ := boundedBinaryPole F hF homF hH sizeF p root
  let : FiniteDimensional K L := finite
  let : NumberField L := NumberField.of_module_finite K L
  have hD : Module.finrank ℚ L ≤ D := by
    rw [← Module.finrank_mul_finrank ℚ K L]
    exact Nat.mul_le_mul_left _ deg
  let ι := algebraMap (𝓞 K) (𝓞 L)
  let ρ := algebraMap (𝓞 L) L
  let κ := L.val.toRingHom.comp ρ
  let ψ := algebraMap (𝓞 K) L
  have compL : ρ.comp ι = ψ := by ext c; rfl
  have compA : κ.comp ι = algebraMap (𝓞 K) (Alg K) := by ext c; rfl
  have κinj : Function.Injective κ := L.val.injective.comp RingOfIntegers.coe_injective
  have polarEval (P : Poly (𝓞 K) 2) (hom : P.IsHomogeneous e) :
      κ (eval u (MvPolynomial.map ι P)) = a^e * aeval p.rep P := by
    rw [evalThrough, compA, show κ ∘ u = a • p.rep from coord,(hom.map _).eval_smul,eval_map]
    rfl
  have atF : eval u (MvPolynomial.map ι F) = 0 := κinj (by rw [polarEval F homF,root,mul_zero,map_zero])
  have atG : eval u (MvPolynomial.map ι G) ≠ 0 := fun h ↦
    mul_ne_zero (pow_ne_zero e ha) numerator (by rw [← polarEval G homG,h,map_zero])
  let b := eval u (MvPolynomial.map ι G) * (m : 𝓞 L)^(2*e)
  have hb : b ≠ 0 := mul_ne_zero atG (pow_ne_zero _ (Nat.cast_ne_zero.mpr hm))
  have coeffs (d) : HouseBound ((MvPolynomial.map ψ G).coeff d) H := by
    rw [coeff_map]
    change HouseBound (algebraMap K L (G.coeff d : K)) H
    exact ⟨IsIntegral.algebraMap (G.coeff d).property,fun w ↦ sizeG d (w.comap (algebraMap K L))⟩
  have numeratorBound := homogeneousEval_house (homG.map ψ) (zero_le_one.trans hH)
    (pow_nonneg (by linarith : 0 ≤ 2*H) e) (fun d _ ↦ coeffs d) (ρ ∘ u)
    (fun i ↦ ⟨(u i).property,sizeU i⟩)
  have arch (w : InfinitePlace L) : w (b : L) ≤ T := by
    change w (ρ (eval u (MvPolynomial.map ι G) * (m:𝓞 L)^(2*e))) ≤ T
    rw [map_mul,map_pow,map_natCast,evalThrough,compL,map_mul,map_pow,w.map_natCast]
    exact (mul_le_mul_of_nonneg_right (numeratorBound.2 w) (by positivity)).trans hval
  obtain ⟨fin,card⟩ := count L hD b hb T hT (span_absNorm_le_of_house hD b (by linarith) arch)
  let divisors := {x : 𝓞 L | x ∣ b ∧ ∀ w : InfinitePlace L, w (x : L) ≤ T}
  let normalize (x : 𝓞 L) := κ x / a
  refine ⟨normalize '' divisors,⟨fin.image normalize, (Nat.cast_le.mpr (Set.ncard_image_le fin)).trans card⟩,?_⟩
  intro z sz content ratio
  let d := ι (z 0)*u 1-ι (z 1)*u 0
  have extContent : (m : 𝓞 L) ∈ Ideal.span (Set.range (ι ∘ z)) := by
    rw [Set.range_comp, ← Ideal.map_span, ← map_natCast ι]
    exact Ideal.mem_map_of_mem _ content
  have divides : d ∣ b := binaryPole_divides _ _ (homF.map ι) (homG.map ι) u (ι ∘ z) atF
    (by rw [← map_eval,← map_eval]; exact map_dvd ι ratio) extContent
  have size (w : InfinitePlace L) : w (d : L) ≤ T := by
    let v := w.comap (algebraMap K L)
    change w (ρ (ι (z 0))*ρ (u 1)-ρ (ι (z 1))*ρ (u 0)) ≤ T
    refine (w.val.sub_le_add _ _).trans ?_
    rw [map_mul,map_mul]
    have term (i j) : w (ρ (ι (z i)))*w (ρ (u j)) ≤ R*(2*H) :=
      mul_le_mul (sz i v) (sizeU j w) (apply_nonneg ..) hR
    exact (add_le_add (term 0 1) (term 1 0)).trans (by linarith)
  refine ⟨d,⟨divides,size⟩,?_⟩
  change κ (ι (z 0)*u 1-ι (z 1)*u 0) / a = _
  apply (div_eq_iff ha).mpr
  simp only [map_sub,map_mul,poleLinearValue]
  have co (i) : κ (u i) = a*p.rep i := congrFun coord i
  have emb (c) : κ (ι c) = algebraMap (𝓞 K) (Alg K) c := DFunLike.congr_fun compA c
  rw [co,co,emb,emb]
  ring

end DimensionGrowth
