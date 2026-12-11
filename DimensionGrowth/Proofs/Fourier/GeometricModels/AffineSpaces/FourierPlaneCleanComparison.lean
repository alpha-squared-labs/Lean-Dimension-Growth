/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierPlaneComplement
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseTensorBound
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierBoundaryComparisonBridge

/-! The canonical extension-by-zero comparison for the one-dimensional
finite Fourier phase on the full reciprocal frequency chart. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] [Fintype k] {T : Type} [CommRing T] [IsDomain T] [IsIntegrallyClosed T] [Algebra k T]
local notation "Base" F:arg => Polynomial F
local notation "ξ" F:arg => (Polynomial.X : Polynomial F)
local notation "R" F:arg => Polynomial (Polynomial F)
local notation "y" F:arg => (Polynomial.X : Polynomial (Polynomial F))
local notation "r" F:arg => algebraMap (Base F) (R F) (ξ F)
local notation "U" F:arg => Localization.Away (ξ F)
local notation "W" F:arg => Localization.Away (r F)
local notation "V" F:arg d:arg => Localization.Away (algebraMap (Base F) (Localization.Away d) (ξ F))
local notation "Cov" E:arg F:arg => AdjoinRoot (infinityFinitePolynomial (Fintype.card E) (ξ F) (-1 : (Polynomial F)ˣ))
local notation "c" E:arg F:arg => algebraMap (Base F) (Cov E F) (ξ F)
local notation "Vup" E:arg F:arg d:arg => Localization.Away (algebraMap (Cov E F) (Localization.Away d) (c E F))
local notation "uu" F:arg => IsLocalization.Away.map (U F) (W F) (algebraMap (Base F) (R F)) (ξ F)
local notation "α" F:arg => (uu F) (IsLocalization.Away.invSelf (S := U F) (ξ F)) *
  algebraMap (R F) (W F) (y F)
attribute [local instance] frequencyPlane_domain
local instance (A : Type) [CommRing A] [IsDomain A] : ConnectedSpace (Spec (.of A)) := inferInstance

variable (p e : ℕ) [Fact p.Prime] [CharP k p] (size : Fintype.card k = p^e)
  (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (order : IsUnit (Fintype.card k : Λ)) (sum : ∑ a : k, ψ a = 0)
  (K : DerivedCategory (EtaleModules.{0,0} Λ (Spec (.of (U T))))) (l : ℤ) (lo : K.IsGE l)
  (N : ℕ) (pos : 0 < N) (unit : IsUnit (N : k)) (van : (N : Λ) = 0)
  (site : BigEtaleSite.{0}) (sa : schemeSizeBelow site.cutoff (Spec (.of (W T))))
  (sn : schemeSizeBelow site.cutoff (Spec (.of (V T (y T)))))
  (sz : schemeSizeBelow site.cutoff (Spec (.of (V T ((y T)+1)))))
  (su : schemeSizeBelow site.cutoff (Spec (.of (Vup k T ((Polynomial.X : Polynomial (Cov k T))+1)))))
  (sv : schemeSizeBelow site.cutoff (Spec (.of (Vup k T (Polynomial.X : Polynomial (Cov k T))))))
  (za : GeometricPoint (Spec (.of (W T))))
local notation "pb" f:arg => etaleModuleDerivedInverseImage.{0,0} Λ f
local notation "h" => Spec.map (CommRingCat.ofHom (uu T))
local notation "pf" => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ (Spec.algebraMap (R T) (W T))
local notation "t" => etaleDerivedTensor.{0,0} Λ (Spec (.of (W T)))
local notation "s" => DerivedCategory.singleFunctor (EtaleModules.{0,0} Λ (Spec (.of (W T)))) 0
local notation "L" o:arg => artinSchreierLevelSheaf k (W T) (α T) Λ ψ site sa za o


local notation "j" => Spec.algebraMap (R T) (W T)
local notation "M" o:arg => ((t).obj ((s).obj (L o))).obj ((pb (h)).obj K)

include order lo in
/-- The actual ringed-site phase integrand on the reciprocal puncture defines
an object of the bounded-below derived category, with the input's lower bound. -/
@[expose] def frequencyPlane_integrandPlus (o : (finiteEtaleFiberFunctor za).obj (cover k (W T) (α T))) :
    DerivedCategory.Plus (EtaleModules.{0,0} Λ (Spec (.of (W T)))) := by
  have nz : r T ≠ 0 := Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero
  have : IsIntegrallyClosed (W T) := isIntegrallyClosed_of_isLocalization (W T) _
    (powers_le_nonZeroDivisors_of_noZeroDivisors nz)
  have : IsNormal (Spec (.of (W T))) := isNormal_spec_of_isIntegrallyClosed (W T)
  have lower := Functor.isGE_obj_mapDerivedCategory (Stacks.EtaleCohomology.etaleModuleInverseImage.{0,0} Λ (h)) K l lo
  exact ⟨M o, ⟨l,phaseRingedTensor_isGE Λ (α T) ψ order site sa za o _ l lower⟩⟩

include size order sum lo pos unit van sn sz su sv in
/-- On the reciprocal chart at infinity the canonical bounded-below comparison
for the original Fourier phase is an isomorphism at every frequency. -/
theorem frequencyPlane_cleanComparison (o : (finiteEtaleFiberFunctor za).obj (cover k (W T) (α T))) :
    IsIso ((etaleModuleDerivedExtensionByZeroToDirectImagePlus.{0,0} Λ (j)).app
      (frequencyPlane_integrandPlus k Λ ψ order K l lo site sa za o)) := by
  apply openComparison_of_unboundedBoundary Λ (frequencyPlane_infinity T) (j) (frequencyPlane_complement T)
  exact frequencyPlane_infinityZero k p e size Λ ψ order sum K l lo N pos unit van site sa sn sz su sv za o

end DimensionGrowth.Fourier
