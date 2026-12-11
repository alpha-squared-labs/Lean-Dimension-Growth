/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.SpecifiedJetCovers
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.AffinePlaneBezout
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! The affine plane-curve point bound for the strong coefficient-height cutoff,
including singular points of the characteristic-zero equation. -/

public noncomputable section
open Filter MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

private theorem planeZeroBox_of_smoothCover {K : Type} [Field K] [NumberField K]
    {e : ℕ} (g : Poly (Integers K) 2) (dg : g.totalDegree = e) (he : 0 < e) (T U : ℝ) (hT : 1 ≤ T) :
    let f := MvPolynomial.map (algebraMap (Integers K) K) g
    Irreducible (geometric f) →
    (∀ {ι : Type} [Finite ι] (x : ι → Vec (Integers K) 2),
      (∀ i, eval (x i) g = 0 ∧ (∃ j, eval (x i) (pderiv j g) ≠ 0) ∧
        (fun j ↦ (x i j:K)) ∈ integralBox K 2 T) →
      ∃ G : Poly K 2, ¬ geometric f ∣ geometric G ∧
        (∀ i, eval (fun j ↦ (x i j:K)) G = 0) ∧ (G.totalDegree:ℝ) ≤ U) →
    CardBound (zeroBox f T) ((e:ℝ)*U + e*(e-1:ℕ)) := by
  intro f irr aux
  let φ := algebraMap (Integers K) K
  have df : f.totalDegree = e := by
    simpa only [f,totalDegree,support_map_of_injective _ RingOfIntegers.coe_injective] using dg
  let finite := zeroBox_finite f T hT
  let S := finite.toFinset
  let reg (x : Vec K 2) := ∃ j, eval x (pderiv j f) ≠ 0
  let good := S.filter reg
  let bad := S.filter fun x ↦ ¬ reg x
  have point (i : good) : i.val ∈ zeroBox f T := finite.mem_toFinset.mp (Finset.mem_filter.mp i.property).1
  let x (i : good) (j : Fin 2) : Integers K := ⟨i.val j,(point i).1.1 j⟩
  have coords (i : good) : φ ∘ x i = i.val := rfl
  have on (i : good) : eval (x i) g = 0 := RingOfIntegers.coe_injective (show φ (eval (x i) g) = φ 0 by
    rw [map_eval,coords,map_zero]; exact (point i).2)
  have smooth (i : good) : ∃ j, eval (x i) (pderiv j g) ≠ 0 := by
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp i.property).2
    refine ⟨j,fun z ↦ hj ?_⟩
    change eval i.val (pderiv j (MvPolynomial.map φ g)) = 0
    rw [← coords i,pderiv_map,← map_eval,z,map_zero]
  obtain ⟨G,proper,cut,degree⟩ := aux x (fun i ↦ ⟨on i,smooth i,(point i).1⟩)
  have goodCount := affinePlaneIntersection_card f G (irreducible_of_geometric irr)
    (fun dv ↦ proper (map_dvd (MvPolynomial.map (algebraMap K (Alg K))) dv)) good
    (fun i hi ↦ ⟨(point ⟨i,hi⟩).2,cut ⟨i,hi⟩⟩)
  have badCount := affinePlaneSingular_card f (irreducible_of_geometric irr) (df ▸ he) bad (by
    intro i hi
    obtain ⟨mem,sing⟩ := Finset.mem_filter.mp hi
    refine ⟨(finite.mem_toFinset.mp mem).2,fun j ↦ by_contra fun non ↦ sing ⟨j,non⟩⟩)
  rw [df] at goodCount badCount
  have part : good.card+bad.card = S.card := Finset.card_filter_add_card_filter_not reg
  have card : (zeroBox f T).ncard ≤ e*G.totalDegree + e*(e-1) := by
    rw [Set.ncard_eq_toFinset_card _ finite,← show good.card+bad.card = finite.toFinset.card from part]
    exact Nat.add_le_add goodCount badCount
  refine ⟨finite,?_⟩
  calc
    _ ≤ (e:ℝ)*G.totalDegree + e*(e-1:ℕ) := by exact_mod_cast card
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left degree (Nat.cast_nonneg e)) le_rfl

private theorem absorb_singularPoints {e : ℕ} (lo : 2 ≤ e) (hi : e ≤ 4)
    {B η W : ℝ} (hb : 1 ≤ B) (hη : 0 ≤ η) (hw : 1 ≤ W) :
    (e:ℝ)*(5*B^η*W)+e*(e-1:ℕ) ≤ 32*B^η*W := by
  have scale : 1 ≤ B^η*W := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hb hη) hw
  have extras : (e:ℝ)*(e-1:ℕ) ≤ 12 := by
    exact_mod_cast (show e*(e-1) ≤ 12 by interval_cases e <;> decide)
  have h := mul_le_mul_of_nonneg_right (show (e:ℝ) ≤ 4 by exact_mod_cast hi)
    (show 0 ≤ 5*(B^η*W) by linarith)
  linarith only [h,extras,scale]

/-- This counts all original K-integral points at relative width T.
Full affine degree b=e at the specified prime gives the factor 1. -/
theorem degreeDrop_planePointCount_of_localModel (bounds : Claim.otherPrimesGain) (gain : Claim.localSmithGain)
    (K : Type) [Field K] [NumberField K] {e b : ℕ} (lo : 2 ≤ e) (hi : e ≤ 4) (hb : 1 ≤ b) (hbe : b ≤ e)
    (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∀ᶠ B : ℝ in atTop, ∀ (g : Poly (Integers K) 2) (T : ℝ), 1 ≤ T → T ≤ B^A → g.totalDegree = e →
      let f := MvPolynomial.map (algebraMap (Integers K) K) g
      Irreducible (geometric f) → largeCoefficients f (B^A) →
      ∀ (k : Type) [Field k] [Fintype k] (red : Integers K →+* k), Function.Surjective red →
        5 < ringChar k → ∀ q : Poly (Integers K) 2, q.totalDegree = e → (MvPolynomial.map red q).totalDegree = b →
        (∀ x, eval x g = 0 → eval x q = 0) →
        let P : ℝ := (RingHom.ker red).absNorm
        P ≤ B^A → CardBound (zeroBox f T)
          (32*B^η*max 1 (T^(1/(e:ℝ))*(weightedCoefficientHeight g T)^(-1/(e:ℝ)^2)*
            P^(-((e:ℝ)-b)/(b*e^2)))) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),curveJet_cover_of_localModel bounds gain K lo hi hb hbe A η hA hη]
    with B hB cover
  intro g T one cap dg f irr size k _ _ red sur ch q dq degRed on P sz
  let W := max 1 (T^(1/(e:ℝ))*(weightedCoefficientHeight g T)^(-1/(e:ℝ)^2)*P^(-((e:ℝ)-b)/(b*e^2)))
  have whole := planeZeroBox_of_smoothCover g dg (by omega) T (5*B^η*W) one irr
    (fun x rows ↦ cover g T one cap dg irr size k red sur ch q dq degRed sz x rows
      (fun i ↦ on (x i) (rows i).1))
  exact ⟨whole.1,whole.2.trans (absorb_singularPoints lo hi hB hη.le (le_max_left ..))⟩

theorem degreeDrop_planePointCount (bounds : Claim.otherPrimesGain) (gain : Claim.localSmithGain)
    (K : Type) [Field K] [NumberField K] {e b : ℕ} (lo : 2 ≤ e) (hi : e ≤ 4) (hb : 1 ≤ b) (hbe : b ≤ e)
    (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∀ᶠ B : ℝ in atTop, ∀ (g : Poly (Integers K) 2) (T : ℝ), 1 ≤ T → T ≤ B^A → g.totalDegree = e →
      let f := MvPolynomial.map (algebraMap (Integers K) K) g
      Irreducible (geometric f) → largeCoefficients f (B^A) →
      ∀ (k : Type) [Field k] [Fintype k] (red : Integers K →+* k), Function.Surjective red →
        5 < ringChar k → (MvPolynomial.map red g).totalDegree = b →
        let P : ℝ := (RingHom.ker red).absNorm
        P ≤ B^A → CardBound (zeroBox f T)
          (32*B^η*max 1 (T^(1/(e:ℝ))*(weightedCoefficientHeight g T)^(-1/(e:ℝ)^2)*
            P^(-((e:ℝ)-b)/(b*e^2)))) := by
  filter_upwards [degreeDrop_planePointCount_of_localModel bounds gain K lo hi hb hbe A η hA hη] with B count
  intro g T loT hiT dg f irr sz k _ _ red sur ch dr P pc
  exact count g T loT hiT dg irr sz k red sur ch g dg dr (fun _ ↦ id) pc

/-- The plane-curve bound with no restriction on the reduction at any
specified prime. A fixed maximal ideal of the number ring contributes
local exponent zero. -/
theorem unprescribed_planePointCount (bounds : Claim.otherPrimesGain)
    (K : Type) [Field K] [NumberField K] {e : ℕ} (lo : 2 ≤ e) (hi : e ≤ 4)
    (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∀ᶠ B : ℝ in atTop, ∀ (g : Poly (Integers K) 2) (T : ℝ), 1 ≤ T → T ≤ B^A → g.totalDegree = e →
      let f := MvPolynomial.map (algebraMap (Integers K) K) g
      Irreducible (geometric f) → largeCoefficients f (B^A) →
        CardBound (zeroBox f T) (32*B^η*max 1 (T^(1/(e:ℝ))*(weightedCoefficientHeight g T)^(-1/(e:ℝ)^2))) := by
  obtain ⟨P,hP⟩ := Ideal.exists_maximal (α := Integers K)
  let := hP
  have np : P ≠ ⊥ := NeZero.ne P
  have ep : 0 < (e:ℝ) := by exact_mod_cast (show 0 < e by omega)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (P.absNorm:ℝ),
    jetCoveringDegree bounds K (r := 2) (e := e) (Or.inr ⟨rfl,lo,hi⟩) A η 0 0 hA hη le_rfl le_rfl]
    with B hB capP cover
  intro g T one cap dg f irr size
  let W := max 1 (T^(1/(e:ℝ))*(weightedCoefficientHeight g T)^(-1/(e:ℝ)^2))
  have whole := planeZeroBox_of_smoothCover g dg (by omega) T (5*B^η*W) one irr (by
    intro ι _ x rows
    have pc : (P.absNorm:ℝ) ≤ B^A := capP.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hB hA)
    obtain ⟨G,nd,on,d⟩ := cover g T P one cap np hP.isPrime pc dg irr size x rows
      (fun t ht p ↦ by simp)
    refine ⟨G,nd,on,?_⟩
    simpa only [W,show (2:ℕ) ≠ 3 by decide,ite_false,show (e:ℝ)/2/(e^2/2) = 1/e by field_simp,
      show -(1/2:ℝ)/((e:ℝ)^2/2) = -1/e^2 by field_simp,neg_zero,zero_div,Real.rpow_zero,mul_one] using d)
  exact ⟨whole.1,whole.2.trans (absorb_singularPoints lo hi hB hη.le (le_max_left ..))⟩

end DimensionGrowth
