/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioActualRelativeCompact

/-! Uniform torsion of relative cohomology survives base change and twisting on the binary cubic
ratio line and the regular-pencil ratio conic. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Stacks.ArtinSchreier
  Stacks.EtaleCohomology Polynomial
namespace DimensionGrowth
open DimensionGrowth.Fourier PhasePair
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  hasSheafify_etaleModules_fourierKernel
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem transportAnnihilator {D : Type*} [Category* D] [Preadditive D] {A B : D}
    (e : A ≅ B) (m : ℕ) (h : m • 𝟙 B = 0) : m • 𝟙 A = 0 := by
  apply (cancel_mono e.hom).mp
  simpa only [Preadditive.nsmul_comp,Preadditive.comp_nsmul,Category.id_comp,Category.comp_id,
    Limits.zero_comp,Limits.comp_zero] using congrArg (fun a : B ⟶ B ↦ e.hom ≫ a) h

variable {k K : Type} [Field k] [Fintype k] [Field K] (U κ : K) (c : Bool)
local notation "R" => LaurentPolynomial K
local notation "S" => ratioTorusSource U c
local notation "rho" => AdjoinRoot.root (Polynomial.X^2-(Polynomial.X-Polynomial.C (ratioTorusCoefficient U c)))
local notation "w" => algebraMap (R) (S) (LaurentPolynomial.C (-κ)) * (rho)
local notation "sp" φ:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom φ))
local notation "g" => Spec.algebraMap (R) (S)
variable [Algebra k (LaurentPolynomial K)] {A D : Type} [CommRing A] [CommRing D] [Algebra k A] [Algebra k D]
    (α : A →ₐ[k] D) (β : ratioTorusSource U c →ₐ[k] D) (f : Spec (.of A) ⟶ Spec (.of (LaurentPolynomial K)))
    [LocallyOfFiniteType f] [IsSeparated f] [QuasiCompact f] (j : CompactificationOf (Over.mk f))
    (sq : IsPullback (sp α) (sp β) f (Spec.algebraMap (LaurentPolynomial K) (ratioTorusSource U c)))
    (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "I" t:arg => etaleModuleInverseImage.{0,0} Λ t
local notation "L" t:arg => affineFourierPhase k Λ ψ B o t
variable (G : EtaleModules.{0,0} Λ (Spec (.of A))) (r : A)

/-- A fixed uniform annihilator of a relative row is preserved on both
ratio charts, including the original phase and its twist by −κρ. Applied
at every integral precision, this also preserves rational vanishing. -/
theorem ratioActualRelativeCompact_annihilator (i : ℤ) (m : ℕ)
    (ann : m • 𝟙 (relativeCompactCohomology Λ f j (G ⊗ L r) i) = 0) :
    m • 𝟙 (relativeCompactCohomology Λ (sp β) (j.baseChange sq)
      (((I (sp α)).obj G) ⊗ (L (α r + β (w)))) i) = 0 := by
  let E := (I (g)) ⋙ tensorRight (L (w))
  have free : IsLocallyFreeEtaleModule Λ (L (w)) := isLocallyFreeEtaleModule_inverseImage Λ _
    (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o)
  have := (additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_of_isLocallyConstantWith (L (w)) free).1
  have Eann := congrArg (fun a ↦ E.map a) ann
  simp only [E.map_nsmul,E.map_id,E.map_zero] at Eann
  let e := ratioActualRelativeCompactIso U κ c α β f j sq Λ ψ B o G r i
  exact transportAnnihilator e m Eann

end DimensionGrowth
