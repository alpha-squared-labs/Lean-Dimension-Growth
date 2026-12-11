/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierInputCoverFrequency
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityBoundaryLift

/-! The unique finite boundary lift in the presentation with frequency
adjoined to the compactified input cover. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type} [CommRing A] (q : ℕ) (hq : 0 < q) (ξ : A)
local notation "Freq" R:arg => Localization.Away (Polynomial.X+1 : Polynomial R)
local notation "B" => AdjoinRoot (infinityFinitePolynomial q ξ (-1 : Aˣ))
local notation "π" => Spec.map (CommRingCat.ofHom (frequencyShift_chartMap A (B)))
local notation "ξ₀" => algebraMap A (Freq A) ξ
local notation "ξ₁" => algebraMap (B) (Freq (B)) (algebraMap A (B) ξ)
local notation "Y" => (-1 : (Freq A)ˣ)
local notation "E" => frequencyShift_coverChartIso q ξ
variable (z : GeometricPoint (Spec (CommRingCat.of (Localization.Away (Polynomial.X+1 : Polynomial A)))))
    (zero : (Spec.preimage z.hom).hom (algebraMap A (Localization.Away (Polynomial.X+1 : Polynomial A)) ξ) = 0)
local notation "z₀" => infinityBoundaryLift q hq (ξ₀) (Y) z.hom zero

/-- The unique lift lies on the shifted frequency chart of the covering input. -/
@[expose] def frequencyShift_coverLift : GeometricPoint (Spec (.of (Freq (B)))) := ⟨_, (z₀) ≫ (E).inv⟩
local notation "z₁" => frequencyShift_coverLift q hq ξ z zero

theorem frequencyShift_coverLift_over : (z₁).hom ≫ (π) = z.hom := by
  change ((z₀) ≫ (E).inv) ≫ (π) = z.hom
  rw [← frequencyShift_coverChartIso_over q ξ, Category.assoc,Iso.inv_hom_id_assoc]
  exact infinityBoundaryLift_over q hq (ξ₀) (Y) z.hom zero

theorem frequencyShift_coverLift_coordinate : (Spec.preimage (z₁).hom).hom (ξ₁) = 0 := by
  have eq := congrArg (fun g => (Spec.preimage g).hom (ξ₀)) (frequencyShift_coverLift_over q hq ξ z zero)
  rw [Spec.preimage_comp,Spec.preimage_map] at eq
  have base : frequencyShift_chartMap A (B) (ξ₀) = (ξ₁) := by
    change frequencyShift_chartMap A (B) (algebraMap (Polynomial A) _ (Polynomial.C ξ)) =
      algebraMap (Polynomial (B)) _ (Polynomial.C (algebraMap A (B) ξ))
    rw [frequencyShift_chartMap_polynomial]; simp
  change (Spec.preimage (z₁).hom).hom (frequencyShift_chartMap A (B) (ξ₀)) = _ at eq
  rw [base] at eq
  exact eq.trans zero

section Stalk
variable [Nontrivial A]
include hq in
theorem frequencyShift_coverChartFinite : IsFinite (π) := by
  have : Module.Finite A (B) := Module.Finite.of_basis (infinityFiniteBasis q ξ (-1) hq)
  have fin : IsFinite (Spec.algebraMap A (B)) := (IsFinite.SpecMap_iff _).2
    (RingHom.finite_algebraMap.mpr inferInstance)
  exact MorphismProperty.of_isPullback (frequencyShift_chartSquare A (B)) fin

variable (Λ : Type) [CommRing Λ]

/-- Every ordinary cohomology stalk of the finite direct image equals the
upstairs cohomology stalk at the explicit lifted boundary point. -/
def frequencyShift_coverLiftStalkIso (K : DerivedCategory (EtaleModules.{0,0} Λ (Spec (.of (Freq (B)))))) (n : ℤ) :
    (Scheme.pointSmallEtale z.hom).sheafFiber.obj ((DerivedCategory.homologyFunctor _ n).obj
      ((etaleModuleDerivedDirectImageUnbounded.{0,0} Λ (π)).obj K)) ≅
      (Scheme.pointSmallEtale (z₁).hom).sheafFiber.obj ((DerivedCategory.homologyFunctor _ n).obj K) := by
  let U := Spec (CommRingCat.of (Freq (B)))
  let V := Spec (CommRingCat.of (Freq A))
  let site := BigEtaleSite.ofSet ({U,V} : Set Scheme.{0})
  have hU : site.Contains U := BigEtaleSite.contains_ofSet _ (by simp)
  have hV : site.Contains V := BigEtaleSite.contains_ofSet _ (by simp)
  let f : site.obj U hU ⟶ site.obj V hV := ObjectProperty.homMk (π)
  have : IsFinite (site.inclusion.map f) := frequencyShift_coverChartFinite q hq ξ
  let l : GeometricLifts site f z := ⟨(z₁).hom, frequencyShift_coverLift_over q hq ξ z zero⟩
  refine finiteDerivedUniqueLiftStalkIso Λ site f z l (fun s => Subtype.ext ?_) K n
  have h := infinityBoundaryLift_unique q hq (ξ₀) (Y) z.hom zero (s.val ≫ (E).hom) (by
    rw [Category.assoc,frequencyShift_coverChartIso_over]; exact s.property)
  change s.val = (z₀) ≫ (E).inv
  simpa only [Category.assoc,Iso.hom_inv_id,Category.comp_id] using congrArg (· ≫ (E).inv) h

end Stalk
end DimensionGrowth.Fourier
