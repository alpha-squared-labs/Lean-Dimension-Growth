/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightAffineResidueDegree
public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticFieldTower

/-! On an arithmetic affine chart it suffices to identify the selected
spectra over the residue fields of its closed points. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (raw : EtaleData) (ι : Coeff →+* ℂ)
local notation "σ" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K] [Algebra K (Alg k)]
    {p n b : ℕ} (I : Ideal (Poly K p)) (g : Poly K p)
    (A : Phase k p n) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
    (desc : A.definedOver) (size : A.bounded b) (nt : ψ ≠ 1) (i : ℕ) (w : ℤ)
local notation "R" => Localization.Away (Ideal.Quotient.mk I g)
local notation "f" => Spec.algebraMap K (R)
local notation "point" L:arg a:arg => (fieldValuedPointsEquiv (f) L (Spec.homEquivAlgHom.symm (a))).1
local notation "coords" a:arg => (principalPolynomialPointsEquiv I g (a)).val

include odd desc size nt in
/-- To prescribe the spectra at all finite-extension points of an arithmetic
parameter chart, it suffices to prescribe them when the evaluating ring
homomorphism is onto its field of values. The exponent is the ratio of the
actual field degree to the scheme-theoretic residue degree. -/
theorem arithmeticSeed_principalChart_weightRoots (Z : Spec (.of (R)) → Multiset ℂ)
    (residue : ∀ (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
      (j : L →ₐ[k] Alg k), (∀ c : K, j (algebraMap K L c) = algebraMap K (Alg k) c) →
      ∀ a : (R) →ₐ[K] L, Function.Surjective a →
        ((σ).eigenvalues A ψ j (coords a) i).filter (fun u ↦ ‖u‖ = (residueSize L)^((w:ℝ)/2)) =
          Z (point L a))
    {E : Type} [Field E] [Fintype E] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
    (j : E →ₐ[k] Alg k) (overK : ∀ c : K, j (algebraMap K E c) = algebraMap K (Alg k) c)
    (a : (R) →ₐ[K] E) :
    ((σ).eigenvalues A ψ j (coords a) i).filter (fun u ↦ ‖u‖ = (residueSize E)^((w:ℝ)/2)) =
      (Z (point E a)).map (· ^ (Module.finrank K E / residueDegree (f) (point E a))) := by
  classical
  let T := IntermediateField.adjoin K (Set.range (coords a))
  let := Fintype.ofFinite T
  obtain ⟨a₀,onto,recover⟩ := principalParameter_residueFactor I g a
  let inc := T.val.restrictScalars k
  have co : extendVec inc.toRingHom (coords a₀) = (coords a) := by
    exact (principalParameter_coordinates_comp I g a₀ T.val).symm.trans (congrArg (fun h ↦ (coords h)) recover)
  have image : (point E a) = (point T a₀) := by
    rw [← recover]
    exact affinePoint_comp_image a₀ T.val
  have actual := residue T (j.comp inc) (fun c ↦ (congrArg j (T.val.commutes c)).trans (overK c)) a₀ onto
  have degree : residueDegree (f) (point E a) = Module.finrank K T := principalParameter_residueDegree I g a
  have exp : Module.finrank K E / residueDegree (f) (point E a) = Module.finrank T E := by
    rw [degree,← Module.finrank_mul_finrank K T E,Nat.mul_div_cancel_left _ Module.finrank_pos]
  have powers := arithmeticSeed_weightRoots_overTower raw ι j inc A ψ odd desc size nt
    (coords a₀) (Module.card_eq_pow_finrank (K:=T) (V:=E)) i w
  rw [co,actual] at powers
  rw [exp,image]
  exact powers

end DimensionGrowth.Deligne
