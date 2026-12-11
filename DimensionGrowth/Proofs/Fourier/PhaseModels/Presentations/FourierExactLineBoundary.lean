/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierExactPhaseTensor
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierPlaneCleanComparison
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierFrequencyShift

/-! The exact tensor used by the Fourier integral has clean extension at
all geometric frequencies on the standard reciprocal chart. -/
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
  (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ (Spec (.of (U T)))))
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
local notation "j" => Spec.algebraMap (R T) (W T)
local notation "L" o:arg => artinSchreierLevelSheaf k (W T) (α T) Λ ψ site sa za o
local notation "ex" o:arg => frequencyShift_exact k Λ ψ site sa za (α T) o
local notation "Kh" => (etaleModuleDerivedInverseImagePlus.{0,0} Λ (h)).obj K
local notation "M" o:arg => (etaleModuleDerivedTensorRight Λ (L o) (ex o)).obj (Kh)

include size order sum pos unit van sn sz su sv in
/-- With the Fourier integral's exact tensor, the restriction of the ordinary
open direct image to the entire closed frequency line at infinity is zero. -/
theorem frequencyPlane_exactInfinityZero (o : (finiteEtaleFiberFunctor za).obj (cover k (W T) (α T))) :
    IsZero ((pb (frequencyPlane_infinity T)).obj ((pf).obj (M o).obj)) := by
  obtain ⟨l,lo⟩ := K.property
  have hz := frequencyPlane_infinityZero k p e size Λ ψ order sum K.obj l lo N pos unit van site sa sn sz su sv za o
  let cmp := (etaleDerived_exactTensorIso Λ _ (L o) (ex o)).app (Kh)
  exact hz.of_iso ((pb (frequencyPlane_infinity T)).mapIso ((pf).mapIso cmp.symm))

include size order sum pos unit van sn sz su sv in
/-- Extension by zero of the exact Fourier integrand on the reciprocal chart
is canonically isomorphic to the ordinary derived open direct image. -/
theorem frequencyPlane_exactCleanComparison (o : (finiteEtaleFiberFunctor za).obj (cover k (W T) (α T))) :
    IsIso ((etaleModuleDerivedExtensionByZeroToDirectImagePlus.{0,0} Λ (j)).app (M o)) :=
  openComparison_of_unboundedBoundary Λ (frequencyPlane_infinity T) (j) (frequencyPlane_complement T) _
    (frequencyPlane_exactInfinityZero k p e size Λ ψ order sum K N pos unit van site sa sn sz su sv za o)

end DimensionGrowth.Fourier
