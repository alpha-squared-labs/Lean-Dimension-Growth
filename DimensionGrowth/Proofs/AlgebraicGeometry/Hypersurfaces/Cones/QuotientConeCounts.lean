/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ProjectiveConeBoxes
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import Mathlib.Algebra.MvPolynomial.Funext

/-! The family of quotient equations in the short vertex quotient bound. Its projective
estimate supplies common constants in every linear coordinate system. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- A surjective quotient and a section compare the derivative ranks in
both directions. No height bound on the section is required. -/
theorem surjectiveQuotient_effective {k : Type} [Field k] [Infinite k] {n m : ℕ}
    (L : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective L) {F : Poly k n} {G : Poly k m}
    (values : ∀ x, eval x F = eval (L x) G) : effective F = effective G := by
  have eqF : F = linearPullback L G := MvPolynomial.funext fun x ↦
    (values x).trans (eval_linearPullback L x G).symm
  obtain ⟨J,split⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have eqG : G = linearPullback J F := MvPolynomial.funext fun x ↦ by
    rw [eval_linearPullback,values,show L (J x) = x from DFunLike.congr_fun split x]
  exact le_antisymm (eqF ▸ effective_pullback_le_effective L G) (eqG ▸ effective_pullback_le_effective J F)

theorem surjectiveQuotient_geoForm {k : Type} [Field k] [CharZero k] {n m d : ℕ}
    (L : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective L)
    {F : Poly k n} {G : Poly k m} (geo : geoForm d F) (values : ∀ x, eval x F = eval (L x) G) :
    geoForm d G := by
  obtain ⟨J, split⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have right (x) : L (J x) = x := DFunLike.congr_fun split x
  have hom : linearPullback J F = G := MvPolynomial.funext fun x ↦
    (eval_linearPullback J x F).trans ((values (J x)).trans (congrArg (fun y ↦ eval y G) (right x)))
  exact splitQuotient_geoForm L J right geo (hom ▸ homogeneous_linearPullback J geo.1)
    (MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm)

/-- For one family of quotients the rectangular constant is chosen before
the equation G, the linear coordinates and the individual side lengths. -/
theorem quotientCone_rectangularCountAt (rect : Claim.rectangularCone)
    (K : Type) [Field K] [NumberField K] (m : ℕ) (hm : 3 ≤ m) (Q : Poly K m → Prop)
    (base : withEpsilon K m (fun G _ ↦ ∃ G' : Poly K m, Q G' ∧
      ∃ e : Vec K m ≃ₗ[K] Vec K m, ∀ x, eval x G = eval (e x) G'))
    (A η : ℝ) (hA : 0 < A) (hη : 0 < η) :
    ∃ C ≥ (1:ℝ), ∀ G : Poly K m, geoForm 3 G → Q G → ∀ (e : Vec K m ≃ₗ[K] Vec K m)
      (T : Vec ℝ m) (t B : ℝ), 2 ≤ B → 1 ≤ t → (∀ i, t ≤ T i ∧ T i ≤ B^A) →
      CardBound (e '' {x | eval x G = 0} ∩ rectBox T) (C * B^η * t^((m:ℝ)-2) * ∏ i, T i/t) := by
  classical
  let family : Set (Set (Vec K m)) := {S | ∃ G : Poly K m, geoForm 3 G ∧ Q G ∧ S = {x | eval x G = 0}}
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hu : 1 ≤ (m:ℝ)-2 := by linarith
  have closed : ∀ S ∈ family, ∀ a : K, ∀ x ∈ S, a • x ∈ S := by
    rintro _ ⟨G,geo,_,rfl⟩ a x (hx : eval x G = 0)
    change eval (a • x) G = 0
    rw [geo.1.eval_smul, hx, mul_zero]
  have common (δ : ℝ) (hδ : 0 < δ) :
      ∃ C : ℝ, ∀ S ∈ family, ∀ (e : Vec K m ≃ₗ[K] Vec K m) (B : ℝ), 1 ≤ B →
        CardBound (e '' S ∩ integralBox K m B) (C * B^((m:ℝ)-2+δ)) := by
    obtain ⟨c, hc, proj⟩ := base (δ/2) (by positivity)
    obtain ⟨H, _, count⟩ := coneBox_of_projectiveCount K m ((m:ℝ)-2) c (δ/2) hu hc (by positivity)
    refine ⟨H, ?_⟩
    rintro _ ⟨G, geo, good, rfl⟩ e B hB
    let F := linearPullback e.symm.toLinearMap G
    have values (x : Vec K m) : eval x F = eval (e.symm x) G := eval_linearPullback _ x G
    have geoF : geoForm 3 F := surjectiveQuotient_geoForm e.toLinearMap e.surjective geo
      (fun x ↦ by simpa only [LinearEquiv.coe_toLinearMap, e.symm_apply_apply] using (values (e x)).symm)
    have bound := count F 3 geoF.1 (fun R hR ↦ proj F geoF R hR ⟨G,good,e.symm,values⟩) B hB
    rw [show 2*(δ/2) = δ by ring] at bound
    apply bound.subset
    rintro _ ⟨⟨x,(hx : eval x G = 0),rfl⟩,box⟩
    exact ⟨box,(values (e x)).trans (by rwa [e.symm_apply_apply])⟩
  obtain ⟨c, bound⟩ := rect K m family ((m:ℝ)-2) A (zero_le_one.trans hu) hA closed common η hη
  refine ⟨max 1 c, le_max_left .., ?_⟩
  intro G geo good e T t B hB ht widths
  have bp : 0 < B := by linarith
  have tp : 0 < t := zero_lt_one.trans_le ht
  have h := bound _ ⟨G,geo,good,rfl⟩ T t B hB ht widths e
  apply h.weaken
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg
    (fun i _ ↦ div_nonneg (tp.le.trans (widths i).1) tp.le))
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg tp.le _)
  exact mul_le_mul_of_nonneg_right (le_max_right 1 c) (Real.rpow_nonneg bp.le _)

theorem quotientCone_rectangularCount (rect : Claim.rectangularCone)
    (K : Type) [Field K] [NumberField K] (m : ℕ) (hm : 3 ≤ m) (Q : Poly K m → Prop)
    (base : withEpsilon K m (fun G _ ↦ ∃ G' : Poly K m, Q G' ∧
      ∃ e : Vec K m ≃ₗ[K] Vec K m, ∀ x, eval x G = eval (e x) G'))
    (A η : ℝ) (hA : 0 < A) (hη : 0 < η) :
    ∃ C ≥ (1:ℝ), ∀ G : Poly K m, geoForm 3 G → Q G → ∀ (e : Vec K m ≃ₗ[K] Vec K m)
      (T : Vec ℝ m) (B : ℝ), 2 ≤ B → (∀ i, B ≤ T i ∧ T i ≤ B^A) →
      CardBound (e '' {x | eval x G = 0} ∩ rectBox T) (C * B^η * B^((m:ℝ)-2) * ∏ i, T i/B) := by
  obtain ⟨C,hC,count⟩ := quotientCone_rectangularCountAt rect K m hm Q base A η hA hη
  exact ⟨C,hC,fun G geo good e T B hB ↦ count G geo good e T B B hB (by linarith)⟩

end DimensionGrowth
