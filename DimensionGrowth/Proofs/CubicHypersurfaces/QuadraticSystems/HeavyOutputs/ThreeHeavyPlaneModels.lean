/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyPencilDivisibility
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Cones.CubicQuotientCoefficients
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights
import Mathlib.Algebra.MvPolynomial.Funext

/-! Bounded binary numerators on the actual light image. The coefficient
and slope denominators are cleared uniformly in the original width,
before the pencil member is counted. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

def pencilSlopeSlice {k : Type} [Field k] (Y : Set (Vec k 4)) (t : k) :
    Set (Vec k 4) := {y ∈ Y | y 1 ≠ 0 ∧ y 0/y 1 = t}

/-- Data on a single fibre, with both degree and coefficient size
specified. The same binary polynomial works for all its light tuples. -/
def pencilPlaneDivisor {K : Type} [Field K] [NumberField K] (S : Set (Vec K 4)) (H : ℝ) : Prop :=
  ∃ (Q : Poly K 2) (d : ℕ), d ≤ 3 ∧ Q.IsHomogeneous d ∧ Q ≠ 0 ∧
    (∀ m ∈ Q.support, HouseBound (Q.coeff m) H) ∧
    ∀ y ∈ S, IsIntegral ℤ (eval ![y 2,y 3] Q / y 1)

private theorem scaled_partialSpan {k : Type} [Field k] {n : ℕ} {ι : Type} (G : Poly k n) (f : ι → Fin n)
    (s : k) (hs : s ≠ 0) : Submodule.span k (Set.range (fun i ↦ pderiv (f i) (s • G))) =
      Submodule.span k (Set.range (fun i ↦ pderiv (f i) G)) := by
  let g := fun i ↦ pderiv (f i) G
  have scale (i) : pderiv (f i) (s • G) = s • g i := (pderiv (f i)).map_smul s G
  simp_rw [scale]
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro _ ⟨i,rfl⟩
  · exact Submodule.smul_mem _ s (Submodule.subset_span (Set.mem_range_self i))
  · change g i ∈ Submodule.span k (Set.range (fun j ↦ s • g j))
    simpa only [inv_smul_smul₀ hs] using (Submodule.span k (Set.range (fun j ↦ s • g j))).smul_mem s⁻¹
      (Submodule.subset_span (Set.mem_range_self (f := fun j ↦ s • g j) i))

private theorem pencilPart_house {K : Type} [Field K] [NumberField K] {G : Poly K 7} (hom : G.IsHomogeneous 3)
    (σ : Equiv.Perm (Fin 7)) {H : ℝ} (hp : 0 ≤ H) (coeff : ∀ m, HouseBound (G.coeff m) H)
    (a b : ℕ) (m : Fin 2 →₀ ℕ) : HouseBound ((threeHeavyPencilPart G σ a b).coeff m) (84*H) := by
  classical
  rw [threeHeavyPencilPart,coeff_sum]
  have card : G.support.card ≤ 84 := (homogeneousSupport_card hom).trans (by decide)
  apply (HouseBound.sum_const _ (R := H) ?_).mono (mul_le_mul_of_nonneg_right (by exact_mod_cast card) hp)
  intro i _
  split_ifs
  · rw [coeff_monomial]
    split_ifs
    · exact coeff i
    · exact ⟨isIntegral_zero,fun v ↦ by simpa using hp⟩
  · simpa using (show HouseBound (0:K) H from ⟨isIntegral_zero,fun v ↦ by simpa using hp⟩)

theorem threeHeavy_boundedPlaneDivisors (K : Type) [Field K] [NumberField K] (A : ℝ) (hA : 1 ≤ A) :
    ∃ D ≥ (1:ℝ), ∀ (R : ℝ) (G : Poly K 7) (σ : Equiv.Perm (Fin 7)) (Y : Set (Vec K 7)),
      2 ≤ R → G.IsHomogeneous 3 → effective G = 7 → threeHeavyBinarySystem G σ →
      (∀ m, HouseBound (G.coeff m) (R^A)) →
      (∀ z ∈ Y, eval z G = 0 ∧ ∀ i, HouseBound (z i) (R^A)) →
      let base := fun z : Vec K 7 ↦ fun j : Fin 4 ↦ z (σ (j.castAdd 3))
      ∃ e : K, ∀ t ≠ e, (pencilSlopeSlice (base '' Y) t).Nonempty →
        pencilPlaneDivisor (pencilSlopeSlice (base '' Y) t) (R^D) := by
  obtain ⟨D,hD,cap⟩ := constant_times_power_bound 168 (5*A)
  refine ⟨D,hD,?_⟩
  intro R G σ Y hR hom rank binary coeff points base
  obtain ⟨e,divisors⟩ := threeHeavy_retainedDivisor G σ hom rank binary (fun m _ ↦ (coeff m).1)
  refine ⟨e,?_⟩
  rintro t away ⟨v,⟨z,hz,rfl⟩,nonzero,slope⟩
  let α := z (σ 0)
  let β := z (σ 1)
  let H := R^A
  have nb : β ≠ 0 := nonzero
  have st : α/β = t := slope
  have ha := (points z hz).2 (σ 0)
  have hb := (points z hz).2 (σ 1)
  have ru : 1 ≤ R := by linarith
  have rp := zero_lt_one.trans_le ru
  have hu : 1 ≤ H := Real.one_le_rpow ru (zero_le_one.trans hA)
  have hpos := zero_lt_one.trans_le hu
  obtain ⟨d,Q,which,homQ,nq,choice,_,div⟩ := divisors α β nb (st ▸ away) ha.1 hb.1
  have deg : d ≤ 3 := by rcases which with h | h <;> omega
  have zeroBound : 0 ≤ 84*H := by positivity
  have coefQ (m) : HouseBound (Q.coeff m) (168*H^2) := by
    have part (a b) := pencilPart_house hom σ hpos.le coeff a b m
    rcases choice with h | h
    · rw [h]
      exact (part 0 0).mono (by nlinarith [sq_nonneg (H-1)])
    · rw [h]
      change HouseBound (α*(threeHeavyPencilPart G σ 1 0).coeff m+β*(threeHeavyPencilPart G σ 0 1).coeff m) _
      exact ((ha.mul (part 1 0)).add (hb.mul (part 0 1))).mono (by change H*(84*H)+H*(84*H) ≤ _; nlinarith)
  have power : HouseBound (β^d) (H^d) :=
    ⟨hb.1.pow _,fun v ↦ by rw [map_pow]; exact pow_le_pow_left₀ (apply_nonneg ..) (hb.2 v) _⟩
  refine ⟨β^d • Q,d,deg,by simpa only [smul_eq_C_mul] using homQ.C_mul (β^d),
    smul_ne_zero (pow_ne_zero _ nb) nq,?_,?_⟩
  · intro m _
    change HouseBound (β^d*Q.coeff m) _
    apply (power.mul (coefQ m)).mono
    calc
      _ ≤ H^3*(168*H^2) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu deg) (by positivity)
      _ = 168*R^(5*A) := by dsimp only [H]; rw [mul_comm (5:ℝ) A,Real.rpow_mul rp.le,Real.rpow_ofNat]; ring
      _ ≤ _ := cap R hR
  · rintro _ ⟨⟨p,hp,rfl⟩,nl,atSlope⟩
    have sp : β*p (σ 0) = α*p (σ 1) := by
      have same : p (σ 0)/p (σ 1) = α/β := atSlope.trans st.symm
      simpa only [mul_comm β] using (div_eq_div_iff (show p (σ 1) ≠ 0 from nl) nb).mp same
    have hit := div p (fun i ↦ ((points p hp).2 i).1) (points p hp).1 nl sp
    rw [homQ.eval_smul] at hit
    have coords : p ∘ threeHeavyMiddle σ = ![p (σ 2),p (σ 3)] := by ext i; fin_cases i <;> rfl
    rw [coords] at hit
    change IsIntegral ℤ (eval ![p (σ 2),p (σ 3)] (β^d • Q)/p (σ 1))
    simpa only [smul_eq_C_mul,map_mul,eval_C] using hit

/-- All the bounds for the seven raw quotient coordinates, the scaled
equation, and the retained numerators refer to the same original box. -/
theorem threeHeavy_originalPlaneDivisors (K : Type) [Field K] [NumberField K] (A : ℝ) (hA : 1 ≤ A) :
    ∃ D ≥ (1:ℝ), ∀ (F : Poly K 9) (G : Poly K 7) (w : Vec ℝ 7) (L : Vec K 9 →ₗ[K] Vec K 7) (R : ℝ),
      2 ≤ R → coeffHeight F ≤ R → G.IsHomogeneous 3 → effective G = 7 →
      threeHeavyBinarySystem G (Tuple.sort w) → Function.Surjective L → (∀ x, eval x F = eval (L x) G) →
      normalWeights G w → (∀ T ≥ (1:ℝ), L '' integralBox K 9 T ⊆ rectBox (fun i ↦ A*T*(A*coeffHeight F)^(w i))) →
      ∃ e : K, ∀ t ≠ e, (pencilSlopeSlice ((threeHeavyBaseMap L (Tuple.sort w)) '' zeroBox F R) t).Nonempty →
        pencilPlaneDivisor (pencilSlopeSlice ((threeHeavyBaseMap L (Tuple.sort w)) '' zeroBox F R) t) (R^D) := by
  obtain ⟨C,hC,model⟩ := cubicQuotient_boundedCoefficients K 9
  obtain ⟨P,hP,cap⟩ := constant_times_power_bound (C*(A*A)^18+A*A) 19
  obtain ⟨D,hD,divisors⟩ := threeHeavy_boundedPlaneDivisors K P hP
  refine ⟨D,hD,?_⟩
  intro F G w L R hR low hom rank binary sur values weights frame
  let M := L.toMatrix'
  have mu : Function.Surjective M.mulVec := fun y ↦ by
    obtain ⟨x,hx⟩ := sur y
    exact ⟨x,(L.toMatrix'_mulVec x).trans hx⟩
  have ind : LinearIndependent K M.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,M.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp mu])
  have ru : 1 ≤ R := by linarith
  have rp := zero_lt_one.trans_le ru
  have ap := zero_lt_one.trans_le hA
  have cp := zero_lt_one.trans_le hC
  have H : 1 ≤ A*coeffHeight F := one_le_mul_of_one_le_of_one_le hA (Height.one_le_mulHeight _)
  have wt (i) : (A*coeffHeight F)^(w i) ≤ A*R := ((Real.rpow_le_rpow_of_exponent_le H (weights.1 i).2).trans_eq
    (Real.rpow_one _)).trans (mul_le_mul_of_nonneg_left low ap.le)
  have row (i j) : integralWidth (M.row i j) ((A*A)*R) := by
    have test : Pi.single j (1:K) ∈ integralBox K 9 1 := by
      constructor
      · intro l; by_cases eq : l = j <;> simp [eq,Pi.single_eq_of_ne,isIntegral_zero,isIntegral_one]
      · intro l v; by_cases eq : l = j <;> simp [eq,Pi.single_eq_of_ne,zero_pow finrank_pos.ne']
    have b := frame 1 le_rfl ⟨_,test,rfl⟩ i
    refine ⟨b.1,fun v ↦ (b.2 v).trans ?_⟩
    rw [mul_one,mul_assoc]
    exact mul_le_mul_of_nonneg_left (wt i) ap.le
  obtain ⟨s,ns,size⟩ := model M G ((A*A)*R) ind hom (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hA hA) ru) (fun i ↦ ⟨fun j ↦ (row i j).1,fun j ↦ (row i j).2⟩)
  have factor : linearPullback M.mulVecLin G = F := by
    rw [show M.mulVecLin = L from LinearMap.mulVecLin_toMatrix' L]
    exact MvPolynomial.funext (fun x ↦ (eval_linearPullback L x G).trans (values x).symm)
  have small : C*coeffHeight F*((A*A)*R)^18 ≤ R^P := by
    calc
      _ ≤ C*R*((A*A)*R)^18 := by gcongr
      _ = (C*(A*A)^18)*R^19 := by ring
      _ ≤ (C*(A*A)^18+A*A)*R^19 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg ap.le ap.le)) (pow_nonneg rp.le _)
      _ ≤ _ := (Real.rpow_natCast R 19) ▸ cap R hR
  have coords : A*R*(A*R) ≤ R^P := by
    calc
      _ = A*A*R^2 := by ring
      _ ≤ (C*(A*A)^18+A*A)*R^19 := mul_le_mul (le_add_of_nonneg_left (mul_nonneg cp.le (by positivity)))
        (pow_le_pow_right₀ ru (by decide)) (pow_nonneg rp.le _) (by positivity)
      _ ≤ _ := (Real.rpow_natCast R 19) ▸ cap R hR
  let σ := Tuple.sort w
  let X := zeroBox F R
  have full : effective (s • G) = 7 := by
    exact (congrArg (fun V : Submodule K (Poly K 7) ↦ finrank K V) (scaled_partialSpan G id s ns)).trans rank
  have bin : threeHeavyBinarySystem (s • G) σ := (scaled_partialSpan G _ s ns).trans binary
  have sh : (s • G).IsHomogeneous 3 := by simpa only [smul_eq_C_mul] using hom.C_mul s
  have active := divisors R (s • G) σ (L '' X) hR sh full bin (fun m ↦ (size m).mono (factor ▸ small)) (by
    rintro _ ⟨x,hx,rfl⟩
    constructor
    · simp [smul_eq_C_mul,← values,hx.2]
    · intro i
      have b := frame R ru ⟨x,hx.1,rfl⟩ i
      exact (HouseBound.of_width b (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA ru)
        (Real.one_le_rpow H (weights.1 i).1))).mono ((mul_le_mul_of_nonneg_left (wt i) (by positivity)).trans coords))
  simp only [Set.image_image] at active
  exact active

end DimensionGrowth
