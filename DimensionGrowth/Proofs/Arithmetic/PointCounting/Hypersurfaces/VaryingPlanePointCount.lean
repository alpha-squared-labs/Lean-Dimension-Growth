/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.JetPlanePointCount
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneCurveBoxModel

/-! The two plane-curve estimates in the strong coefficient-height cutoff for varying integral equations.
The chosen bounded model can vanish identically modulo the specified
prime. The local divisibility is obtained using the supplied equation
on precisely the same rows as the bounded model. -/

public noncomputable section
open Filter MvPolynomial NumberField
namespace DimensionGrowth

private theorem planeCount_of_boxModel {K : Type} [Field K] [NumberField K] {e : ℕ}
    (hi : e ≤ 4) (g : Poly (Integers K) 2) (dg : g.totalDegree = e) {B T E η : ℝ}
    (hB : 1 ≤ B) (hη : 0 ≤ η) (W : ℝ → ℝ) (oneW : ∀ m, 1 ≤ W m) :
    let φ := algebraMap (Integers K) K
    let f := MvPolynomial.map φ g
    Irreducible (geometric f) →
    (CardBound (zeroBox f T) ((e:ℝ)^2) ∨ ∃ (a : K) (G : Poly (Integers K) 2), a ≠ 0 ∧
      MvPolynomial.map φ G = C a*f ∧ largeCoefficients (C a*f) (B^E)) →
    (∀ G : Poly (Integers K) 2, G.totalDegree = e → Irreducible (geometric (MvPolynomial.map φ G)) →
      largeCoefficients (MvPolynomial.map φ G) (B^E) → (∀ x, eval x G = 0 → eval x g = 0) →
      CardBound (zeroBox (MvPolynomial.map φ G) T) (32*B^η*W (weightedCoefficientHeight G T))) →
    CardBound (zeroBox f T) (32*B^η*W (weightedCoefficientHeight g T)) := by
  intro φ f irr alt count
  rcases alt with small | ⟨a,G,na,model,size⟩
  · apply small.weaken
    have le16 : (e:ℝ)^2 ≤ 16 := by exact_mod_cast (show e^2 ≤ 16 by
      exact (Nat.pow_le_pow_left hi 2 : e^2 ≤ 4^2))
    have scale := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hB hη) (oneW (weightedCoefficientHeight g T))
    linarith only [le16,scale]
  have nf : f ≠ 0 := fun z ↦ irr.ne_zero (by simp [z,geometric])
  have ng : g ≠ 0 := fun z ↦ nf (by simp [f,z])
  have deg (p : Poly (Integers K) 2) : (MvPolynomial.map φ p).totalDegree = p.totalDegree := by
    simp only [φ,totalDegree,support_map_of_injective _ RingOfIntegers.coe_injective]
  have dG : G.totalDegree = e := by
    rw [← deg G,model,totalDegree_mul_of_isDomain (C_ne_zero.mpr na) nf,totalDegree_C,zero_add]
    exact (deg g).trans dg
  let ι := algebraMap K (Alg K)
  have ig : Irreducible (geometric (MvPolynomial.map φ G)) := by
    have eq : geometric (MvPolynomial.map φ G) = C (ι a)*geometric f := by simp [model,geometric,ι]
    exact eq ▸ (irreducible_isUnit_mul (((map_ne_zero ι).mpr na).isUnit.map C)).mpr irr
  have on (x : Vec (Integers K) 2) (hx : eval x G = 0) : eval x g = 0 := by
    have z : eval (φ ∘ x) (MvPolynomial.map φ G) = 0 := by rw [← map_eval,hx,map_zero]
    rw [model,map_mul,eval_C] at z
    exact RingOfIntegers.coe_injective (show φ (eval x g) = φ 0 by
      rw [map_eval,map_zero]; exact (mul_eq_zero.mp z).resolve_left na)
  have same : zeroBox (MvPolynomial.map φ G) T = zeroBox f T := by ext x; simp [model,zeroBox,na]
  have bound := count G dG ig (model ▸ size) on
  rwa [same,weightedHeight_proportional ng na model T] at bound

/-- The plane-curve degree-drop estimate, with all constants chosen before the equation, prime
and box. No bound on the coefficients of the supplied model is assumed. -/
theorem varyingPlaneCurve_degreeDrop (bounds : Claim.otherPrimesGain) (gain : Claim.localSmithGain)
    (K : Type) [Field K] [NumberField K] {e b : ℕ} (lo : 2 ≤ e) (hi : e ≤ 4) (hb : 1 ≤ b) (hbe : b ≤ e)
    (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∀ᶠ B : ℝ in atTop, ∀ (g : Poly (Integers K) 2) (T : ℝ), 1 ≤ T → T ≤ B^A → g.totalDegree = e →
      let f := MvPolynomial.map (algebraMap (Integers K) K) g
      Irreducible (geometric f) →
      ∀ (k : Type) [Field k] [Fintype k] (red : Integers K →+* k), Function.Surjective red →
        5 < ringChar k → (MvPolynomial.map red g).totalDegree = b →
        let P : ℝ := (RingHom.ker red).absNorm
        P ≤ B^A → CardBound (zeroBox f T)
          (32*B^η*max 1 (T^(1/(e:ℝ))*(weightedCoefficientHeight g T)^(-1/(e:ℝ)^2)*
            P^(-((e:ℝ)-b)/(b*e^2)))) := by
  obtain ⟨E,hE,models⟩ := planeCurve_boxModel K e A
  filter_upwards [eventually_ge_atTop (2:ℝ),degreeDrop_planePointCount_of_localModel bounds gain K lo hi hb hbe
    E η (hA.trans ((le_max_right ..).trans hE)) hη] with B hB count
  intro g T hT cap dg f irr k _ _ red sur ch dr P pc
  have df : f.totalDegree = e := by simpa only [f,totalDegree,support_map_of_injective _ RingOfIntegers.coe_injective] using dg
  have bigger := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ B) ((le_max_right ..).trans hE)
  exact planeCount_of_boxModel hi g dg (by linarith) hη.le
    (fun m ↦ max 1 (T^(1/(e:ℝ))*m^(-1/(e:ℝ)^2)*P^(-((e:ℝ)-b)/(b*e^2)))) (fun _ ↦ le_max_left ..)
    irr (models B T hB hT cap f df irr) (fun G dG ig size on ↦
      count G T hT (cap.trans bigger) dG ig size k red sur ch g dg dr on (pc.trans bigger))

/-- The same varying-curve estimate without selecting a prime. -/
theorem varyingPlaneCurve_unprescribed (bounds : Claim.otherPrimesGain)
    (K : Type) [Field K] [NumberField K] {e : ℕ} (lo : 2 ≤ e) (hi : e ≤ 4)
    (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∀ᶠ B : ℝ in atTop, ∀ (g : Poly (Integers K) 2) (T : ℝ), 1 ≤ T → T ≤ B^A → g.totalDegree = e →
      let f := MvPolynomial.map (algebraMap (Integers K) K) g
      Irreducible (geometric f) → CardBound (zeroBox f T)
        (32*B^η*max 1 (T^(1/(e:ℝ))*(weightedCoefficientHeight g T)^(-1/(e:ℝ)^2))) := by
  obtain ⟨E,hE,models⟩ := planeCurve_boxModel K e A
  filter_upwards [eventually_ge_atTop (2:ℝ),unprescribed_planePointCount bounds K lo hi
    E η (hA.trans ((le_max_right ..).trans hE)) hη] with B hB count
  intro g T hT cap dg f irr
  have df : f.totalDegree = e := by simpa only [f,totalDegree,support_map_of_injective _ RingOfIntegers.coe_injective] using dg
  have bigger := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ B) ((le_max_right ..).trans hE)
  exact planeCount_of_boxModel hi g dg (by linarith) hη.le
    (fun m ↦ max 1 (T^(1/(e:ℝ))*m^(-1/(e:ℝ)^2))) (fun _ ↦ le_max_left ..)
    irr (models B T hB hT cap f df irr) (fun G dG ig size _ ↦ count G T hT (cap.trans bigger) dG ig size)

end DimensionGrowth
