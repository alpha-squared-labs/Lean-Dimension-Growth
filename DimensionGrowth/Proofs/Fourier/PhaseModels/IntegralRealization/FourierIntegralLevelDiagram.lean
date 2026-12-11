/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierOpenCurveAdic
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientEpimorphisms
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperExtensionByZero
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilModTwoIncidenceFrobenius

/-! The regular binary coefficient system on the affine phase scheme,
viewed in the single category of sheaves of integral group-ring modules. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k]
/-- A compatible family of finite sheaves with its specified semilinear
successor maps defines an actual diagram over the integral group ring. -/
def fourierIntegralCoefficientDiagram {U : Scheme.{0}} (F : ∀ n, ModSheaf U (Level k n))
    (v : ∀ n, F (n+1) ⟶ (restrictCoeff U (reduce k n.le_succ)).obj (F n)) :
    ℕᵒᵖ ⥤ ModSheaf U (Integral k) :=
  Functor.ofOpSequence (X := fun n ↦ (restrictCoeff U (modPow k n)).obj (F n))
    fun n ↦ restrictTriangleMap (reduce k n.le_succ) (v n)
      (modPow k (n+1)) (modPow k n) (reduce_comp_modPow k n.le_succ)

variable {A : Type} [CommRing A] [Nontrivial A] [Algebra k A] (r : A)
local notation "V" => Spec (.of A)
local notation "et" => (finiteEtale_fibre k A r).1
local notation "L" n:arg => levelSheaf r et n

/-- All regular sheaves on the phase scheme over the same coefficient ring.
Successor maps are induced by reduction of the universal character. -/
def fourierIntegralLevelDiagram : ℕᵒᵖ ⥤ Sheaf (V).smallEtaleTopology (ModuleCat.{0} (Integral k)) :=
  fourierIntegralCoefficientDiagram (fun n ↦ L n)
    (fun n ↦ changeCharacterSheaf (reduce k n.le_succ) r et _ _ (change_universal k _))

@[simp] theorem fourierIntegralLevelDiagram_map_succ (n : ℕ) :
    (fourierIntegralLevelDiagram (k := k) r).map (homOfLE n.le_succ).op =
      restrictTriangleMap (reduce k n.le_succ)
        (changeCharacterSheaf (reduce k n.le_succ) r et _ _ (change_universal k _))
        (modPow k (n+1)) (modPow k n) (reduce_comp_modPow k n.le_succ) :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

/-- Annihilation holds as a morphism of sheaves over the integral ring, so
any additive realization also inherits the same finite-level annihilator. -/
theorem fourierIntegralLevelDiagram_annihilator (n : ℕ) :
    (2^n : ℕ) • 𝟙 ((fourierIntegralLevelDiagram (k := k) r).obj ⟨n⟩) = 0 := by
  have h : ((2^n : ℕ) : Level k n) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg (algebraMap (ZMod (2^n)) (Level k n)) (ZMod.natCast_self (2^n))
  apply Sheaf.hom_ext
  ext U x
  have killed (y : (L n).obj.obj U) : (2^n : ℕ) • y = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (Level k n),h,zero_smul]
  exact killed x

variable (X : Scheme.{0}) (B : Type) [CommRing B]

/-- Ordinary étale cohomology as a functor of module sheaves, retaining the
coefficient action on actual sheaf cohomology in every degree. -/
abbrev fourierModuleCohomologyFunctor (d : ℕ) :
    Sheaf X.smallEtaleTopology (ModuleCat.{0} B) ⥤ ModuleCat.{0} B :=
  realizedLinearFunctor B (Sheaf.functorH.{0} _ d)

/-- For any map of coefficient rings, restriction before ordinary étale
cohomology carries exactly the restricted action on cohomology. -/
def fourierModuleCohomology_restrictScalars {D : Type} [CommRing D] (h : B →+* D)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} D)) (d : ℕ) :
    moduleCohomology ((restrictCoeff X h).obj F) d ≅ (ModuleCat.restrictScalars h).obj (moduleCohomology F d) :=
  Iso.refl _

end DimensionGrowth
