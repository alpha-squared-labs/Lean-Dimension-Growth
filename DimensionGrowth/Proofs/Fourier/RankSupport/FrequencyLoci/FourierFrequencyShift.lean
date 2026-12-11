/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityFrequencyRing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ArtinSchreierKernelProduct

/-! The frequency shift by one used by Katz–Laumon, Theorem 2.4.1, p. 157.
It identifies the invertible frequency chart with a neighbourhood of the zero
section. The correction to the Fourier phase is pulled back from the input. -/
public noncomputable section
open Polynomial CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
open scoped MonoidalCategory
namespace DimensionGrowth.Fourier
set_option autoImplicit false
variable (A : Type) [CommRing A]
local notation "S" => Localization.Away (Polynomial.X + 1 : A[X])
local notation "Y₁" => (Polynomial.algEquivAevalXAddC (1 : A))
private theorem shiftPowers : (Submonoid.powers (Polynomial.X : A[X])).map (Y₁).toRingEquiv.toMonoidHom =
    Submonoid.powers (Polynomial.X + 1 : A[X]) := by
  rw [Submonoid.map_powers]
  congr 1
  simp [Polynomial.algEquivAevalXAddC_apply]

/-- Pullback by translation identifies the old chart with the open where the translated frequency is a unit. -/
def frequencyShiftChart : InfinityFrequencyRing A ≃+* (S) :=
  IsLocalization.ringEquivOfRingEquiv _ _ (Y₁).toRingEquiv (shiftPowers A)

theorem frequencyShiftChart_polynomial (f : A[X]) :
    frequencyShiftChart A (algebraMap A[X] (InfinityFrequencyRing A) f) =
      algebraMap A[X] (S) ((Y₁) f) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ _

/-- Every field-valued point of frequency zero lies in the shifted chart and has translated frequency one. -/
theorem frequencyShift_zero {F : Type*} [Field F] (v : A[X] →+* F) (h : v Polynomial.X = 0) :
    v (Polynomial.X + 1) = 1 ∧ IsUnit (v (Polynomial.X + 1)) := by simp [h]

section Phase
open Stacks.ArtinSchreier
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
variable (k : Type) [Field k] [Fintype k] [Algebra k A] [ConnectedSpace (Spec (CommRingCat.of A))] (Λ : Type) [CommRing Λ] [Finite Λ]
    (ψ : AddChar k Λ) (site : BigEtaleSite.{0}) (small : schemeSizeBelow site.cutoff (Spec (CommRingCat.of A)))
    (x y : A) (z : GeometricPoint (Spec (CommRingCat.of A)))
local notation "L" g:arg q:arg => artinSchreierLevelSheaf k A g Λ ψ site small z q

/-- On the shifted chart tensoring by the input phase at minus one recovers the original kernel. -/
theorem frequencyShift_phase
    (p : (finiteEtaleFiberFunctor z).obj (cover k A (-x)))
    (q : (finiteEtaleFiberFunctor z).obj (cover k A (x * (y + 1))))
    (o : (finiteEtaleFiberFunctor z).obj (cover k A (x*y))) :
    Nonempty (L (-x) p ⊗ L (x * (y+1)) q ≅ L (x*y) o) :=
  nonempty_artinSchreierLevelSheaf_tensor_iso_of_add_eq k Λ ψ site small _ _ _ (by ring) z p q o
end Phase
end DimensionGrowth.Fourier
