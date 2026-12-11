/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.JetCoveringDegree
public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.LocalSmithGain
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! The local cubic surface class and the plane degree-drop branch of the strong coefficient-height cutoff.
The Hilbert rank, local matrix and the original rows are identified before
invoking the global covering-degree estimate. -/

public noncomputable section
open Filter NumberField MvPolynomial
namespace DimensionGrowth

theorem specifiedSurfaceJet_cover (bounds : Claim.otherPrimesGain) (gain : Claim.localSmithGain)
    (K : Type) [Field K] [NumberField K] (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∀ᶠ B : ℝ in atTop, ∀ (g : Poly (Integers K) 3) (T : ℝ), 1 ≤ T → T ≤ B^A → g.totalDegree = 3 →
      let f := MvPolynomial.map (algebraMap (Integers K) K) g
      Irreducible (geometric f) → largeCoefficients f (B^A) →
      ∀ (k : Type) [Field k] [Fintype k] (red : Integers K →+* k),
        Function.Surjective red → 5 < ringChar k → (MvPolynomial.map red g).totalDegree = 3 →
        Irreducible (geometric (MvPolynomial.map red g)) →
        let P : ℝ := (RingHom.ker red).absNorm
        P ≤ B^A → ∀ {ι : Type} [Finite ι] (x : ι → Vec (Integers K) 3),
          (∀ i, eval (x i) g = 0 ∧ (fun j ↦ (x i j:K)) ∈ integralBox K 3 T) →
          (∃ z : Vec k 3, (∀ i j, red (x i j) = z j) ∧ ∃ j, eval z (pderiv j (MvPolynomial.map red g)) ≠ 0) →
          ∃ G : Poly K 3, ¬ geometric f ∣ geometric G ∧ (∀ i, eval (fun j ↦ (x i j:K)) G = 0) ∧
            (G.totalDegree:ℝ) ≤ 5*B^η*max 1 (T^(1/Real.sqrt 3)*
              (weightedCoefficientHeight g T)^(-1/(6*Real.sqrt 3))*P^(-7/(4*Real.sqrt 3))) := by
  obtain ⟨L,localBound⟩ := gain K
  let J := max 0 L
  filter_upwards [jetCoveringDegree bounds K (r := 3) (e := 3) (Or.inl ⟨rfl,rfl⟩) A η (7/4) J
    hA hη (by norm_num) (le_max_left ..)] with B cover
  intro g T one cap dg f irr size k _ _ red sur ch degRed geoRed P pc ι _ x rows jets
  obtain ⟨z,reduce,j,smooth⟩ := jets
  have good (i) : eval (x i) (pderiv j g) ≠ 0 := by
    intro eq
    apply smooth
    rw [show z = red ∘ x i from (funext (reduce i)).symm,pderiv_map,← map_eval,eq,map_zero]
  have localDiv (t : ℕ) (ht : 4 ≤ t) (p : Fin ((t+3).choose 3-(t-3+3).choose 3) ↪ ι) :
      monomialIdeal (x ∘ p) t ≤ (RingHom.ker red)^⌊(7/4:ℝ)*t^3-J*t^2⌋₊ := by
    have rank : (t+3).choose 3-(t-3+3).choose 3 = cubicPieceRank t := by
      rw [Nat.sub_add_cancel (by omega : 3 ≤ t),choose_cubicPieceRank]; omega
    have bound {m : ℕ} (hm : m = cubicPieceRank t) (y : Fin m → Vec (Integers K) 3)
        (jet : jetContext red g y) : monomialIdeal y t ≤ (RingHom.ker red)^⌊7*(t:ℝ)^3/4-L*t^2⌋₊ := by
      subst m
      exact (localBound k red sur ch t ht).1 g y dg degRed geoRed jet
    have depth := bound rank (x ∘ p) ⟨fun i ↦ (rows (p i)).1,z,fun i ↦ reduce (p i),j,smooth⟩
    apply depth.trans (Ideal.pow_le_pow_right (Nat.floor_le_floor ?_))
    linarith only [mul_le_mul_of_nonneg_right (le_max_right 0 L) (sq_nonneg (t:ℝ))]
  obtain ⟨G,proper,on,degree⟩ := cover g T (RingHom.ker red) one cap (residueKernel_ne_bot red (by omega))
    (RingHom.ker_isPrime red) pc dg irr size x (fun i ↦ ⟨(rows i).1,⟨j,good i⟩,(rows i).2⟩) localDiv
  refine ⟨G,proper,on,?_⟩
  simpa only [ite_true,P,show -(1/6:ℝ)/Real.sqrt 3 = -1/(6*Real.sqrt 3) by ring,
    show -(7/4:ℝ)/Real.sqrt 3 = -7/(4*Real.sqrt 3) by ring] using degree

theorem curveHilbertRank {e t : ℕ} (lo : 2 ≤ e) (hi : e ≤ 4) (ht : e ≤ t) :
    (t+2).choose 2-(t-e+2).choose 2 = e*(t+1)-e*(e-1)/2 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [Nat.add_comm e u,Nat.add_sub_cancel]
  have pas (i : ℕ) : (i+1).choose 2 = i+i.choose 2 := by simpa using Nat.choose_succ_succ i 1
  have p₀ := pas (u+2)
  have p₁ := pas (u+3)
  have p₂ := pas (u+4)
  have p₃ := pas (u+5)
  interval_cases e <;> simp only [Nat.add_assoc,Nat.reduceAdd] at p₀ p₁ p₂ p₃ ⊢ <;> omega

/-- The equation used at the specified prime may differ from the bounded
equation used elsewhere. Both must vanish on the original evaluation rows. -/
theorem curveJet_cover_of_localModel (bounds : Claim.otherPrimesGain) (gain : Claim.localSmithGain)
    (K : Type) [Field K] [NumberField K] {e b : ℕ} (lo : 2 ≤ e) (hi : e ≤ 4) (hb : 1 ≤ b) (hbe : b ≤ e)
    (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∀ᶠ B : ℝ in atTop, ∀ (g : Poly (Integers K) 2) (T : ℝ), 1 ≤ T → T ≤ B^A → g.totalDegree = e →
      let f := MvPolynomial.map (algebraMap (Integers K) K) g
      Irreducible (geometric f) → largeCoefficients f (B^A) →
      ∀ (k : Type) [Field k] [Fintype k] (red : Integers K →+* k), Function.Surjective red →
        5 < ringChar k → ∀ q : Poly (Integers K) 2,
        q.totalDegree = e → (MvPolynomial.map red q).totalDegree = b →
        let P : ℝ := (RingHom.ker red).absNorm
        P ≤ B^A → ∀ {ι : Type} [Finite ι] (x : ι → Vec (Integers K) 2),
          (∀ i, eval (x i) g = 0 ∧ (∃ j, eval (x i) (pderiv j g) ≠ 0) ∧
            (fun j ↦ (x i j:K)) ∈ integralBox K 2 T) →
          (∀ i, eval (x i) q = 0) →
          ∃ G : Poly K 2, ¬ geometric f ∣ geometric G ∧ (∀ i, eval (fun j ↦ (x i j:K)) G = 0) ∧
            (G.totalDegree:ℝ) ≤ 5*B^η*max 1 (T^(1/(e:ℝ))*(weightedCoefficientHeight g T)^(-1/(e:ℝ)^2)*
              P^(-((e:ℝ)-b)/(b*e^2))) := by
  obtain ⟨L,localBound⟩ := gain K
  let J := max 0 L
  let γ := ((e:ℝ)-b)/(2*b)
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have ep : 0 < (e:ℝ) := by exact_mod_cast (hb.trans hbe)
  have gpos : 0 ≤ γ := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hbe)) (by positivity)
  filter_upwards [jetCoveringDegree bounds K (r := 2) (e := e) (Or.inr ⟨rfl,lo,hi⟩) A η γ J
    hA hη gpos (le_max_left ..)] with B cover
  intro g T one cap dg f irr size k _ _ red sur ch q dq degRed P pc ι _ x rows onLocal
  have localDiv (t : ℕ) (ht : 4 ≤ t) (p : Fin ((t+2).choose 2-(t-e+2).choose 2) ↪ ι) :
      monomialIdeal (x ∘ p) t ≤ (RingHom.ker red)^⌊γ*t^2-J*t⌋₊ := by
    rcases lt_or_eq_of_le hbe with drop | rfl
    · have bound {m : ℕ} (hm : m = e*(t+1)-e*(e-1)/2) (y : Fin m → Vec (Integers K) 2)
          (on : ∀ i, eval (y i) q = 0) : monomialIdeal y t ≤
            (RingHom.ker red)^⌊((e:ℝ)-b)*t^2/(2*b)-L*t⌋₊ := by
        subst m
        exact (localBound k red sur ch t ht).2 e b hb drop hi (hi.trans ht) q y dq degRed on
      have depth := bound (curveHilbertRank lo hi (hi.trans ht)) (x ∘ p) (fun i ↦ onLocal (p i))
      apply depth.trans (Ideal.pow_le_pow_right (Nat.floor_le_floor ?_))
      apply sub_le_sub _ (mul_le_mul_of_nonneg_right (le_max_right 0 L) (Nat.cast_nonneg t (α := ℝ)))
      dsimp only [γ]
      rw [div_mul_eq_mul_div]
    · have zero : γ = 0 := by simp [γ]
      rw [zero,zero_mul,zero_sub,Nat.floor_of_nonpos (neg_nonpos.mpr (mul_nonneg (le_max_left ..) (Nat.cast_nonneg t)))]
      simp
  have divis (t : ℕ) (ht : 4 ≤ t) := localDiv t ht
  obtain ⟨G,proper,on,d⟩ := cover g T (RingHom.ker red) one cap (residueKernel_ne_bot red (by omega))
    (RingHom.ker_isPrime red) pc dg irr size x rows (by simpa only [Nat.reduceSub,pow_one] using divis)
  refine ⟨G,proper,on,?_⟩
  simpa only [show (2:ℕ) ≠ 3 by decide,ite_false,show (e:ℝ)/2/(e^2/2) = 1/e by field_simp,
    show -(1/2:ℝ)/((e:ℝ)^2/2) = -1/e^2 by field_simp,
    show -γ/((e:ℝ)^2/2) = -((e:ℝ)-b)/(b*e^2) by dsimp [γ]; field_simp] using d

theorem specifiedCurveJet_cover (bounds : Claim.otherPrimesGain) (gain : Claim.localSmithGain)
    (K : Type) [Field K] [NumberField K] {e b : ℕ} (lo : 2 ≤ e) (hi : e ≤ 4) (hb : 1 ≤ b) (hbe : b ≤ e)
    (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∀ᶠ B : ℝ in atTop, ∀ (g : Poly (Integers K) 2) (T : ℝ), 1 ≤ T → T ≤ B^A → g.totalDegree = e →
      let f := MvPolynomial.map (algebraMap (Integers K) K) g
      Irreducible (geometric f) → largeCoefficients f (B^A) →
      ∀ (k : Type) [Field k] [Fintype k] (red : Integers K →+* k), Function.Surjective red →
        5 < ringChar k → (MvPolynomial.map red g).totalDegree = b →
        let P : ℝ := (RingHom.ker red).absNorm
        P ≤ B^A → ∀ {ι : Type} [Finite ι] (x : ι → Vec (Integers K) 2),
          (∀ i, eval (x i) g = 0 ∧ (∃ j, eval (x i) (pderiv j g) ≠ 0) ∧
            (fun j ↦ (x i j:K)) ∈ integralBox K 2 T) →
          ∃ G : Poly K 2, ¬ geometric f ∣ geometric G ∧ (∀ i, eval (fun j ↦ (x i j:K)) G = 0) ∧
            (G.totalDegree:ℝ) ≤ 5*B^η*max 1 (T^(1/(e:ℝ))*(weightedCoefficientHeight g T)^(-1/(e:ℝ)^2)*
              P^(-((e:ℝ)-b)/(b*e^2))) := by
  filter_upwards [curveJet_cover_of_localModel bounds gain K lo hi hb hbe A η hA hη] with B cover
  intro g T one cap dg f irr size k _ _ red sur ch dr P pc ι _ x rows
  exact cover g T one cap dg irr size k red sur ch g dg dr pc x rows (fun i ↦ (rows i).1)

end DimensionGrowth
