/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseSmoothImageDegree
public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseSmoothProperFiniteModel
public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseHigherFiniteDescent
public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseRecoverAmbient
import all DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseGenericAlteration

/-! Finiteness of ordinary direct images by induction on cohomological degree,
using finite covers of dense opens admitting smooth proper models. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
  Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (k : Type) [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsNoetherianRing A]
  (p : Spec (.of A) ⟶ Spec (.of k)) [LocallyOfFiniteType p] (ℓ : ℕ) [Fact ℓ.Prime]
  (hi : IsUnit (ℓ : k))
local notation "Y" => Spec (.of A)

include hi in
/-- If bounded-dimensional smooth sources have finite covers of dense opens
in bounded-dimensional smooth proper models, their ordinary direct images
of the residue unit are constructible in every degree, over the given base. -/
theorem smoothResidueImageDegree_of_finiteModels (cap : ℕ)
    (models : ∀ {S : Scheme.{0}} [IsIntegral S] [IsNoetherian S] (f : S ⟶ (Y)) [IsSeparated f]
      (n : ℕ) [SmoothOfRelativeDimension n (f ≫ p)], n ≤ cap → HasSmoothProperFiniteModel k p f cap)
    (q : ℕ) : SmoothResidueImageDegree k p ℓ cap q := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    cases q with
    | zero => exact smoothResidueImageDegree_zero k p ℓ cap
    | succ q =>
      intro S _ _ f _ n _ hn
      obtain ⟨U,T,X,s,v,t,π,_,_,_,_,_,_,_,fac,nX,bound,_⟩ := models f n hn
      have : IsNoetherian U := alterationOpenNoetherian s
      have : IsIntegral U := isIntegral_of_isOpenImmersion s
      obtain ⟨O,ne,onOpen⟩ := denseOpen_higherResidue_of_finiteSurjection ℓ f s v q
        (fun O ne L loc => by
          have : Nonempty O.toScheme := ne.to_subtype
          have : IsIntegral O.toScheme := isIntegral_of_isOpenImmersion O.ι
          have : IsNoetherian O.toScheme := alterationOpenNoetherian O.ι
          have : SmoothOfRelativeDimension n ((O.ι ≫ s ≫ f) ≫ p) := by
            rw [← Category.assoc O.ι s f,Category.assoc,← zero_add n]
            infer_instance
          exact smoothResidueImageDegree_lisse k p ℓ cap q (ih q (by omega)) _ n hn L loc)
        (fun O ne => by
          have : Nonempty O.toScheme := ne.to_subtype
          have : Nonempty (pullback v O.ι).carrier :=
            ⟨Classical.choose ((pullback.snd v O.ι).surjective (Classical.choice (inferInstance : Nonempty O.toScheme)))⟩
          rw [fac,← Category.assoc]
          apply smoothProperModel_higherResidue_arbitraryBoundary_of_lowerStrata k (π ≫ p) ℓ hi π nX (q+1)
          intro Z _ _ u _ d c _ hc dim _ r _ degree
          have : SmoothOfRelativeDimension d ((u ≫ π) ≫ p) := by rw [Category.assoc]; infer_instance
          exact ih r (by omega) (u ≫ π) d (by omega))
      have : Nonempty O.toScheme := ne.to_subtype
      apply smoothModel_ambient_higherResidue_of_denseOpen_and_lowerStrata k ℓ hi (f ≫ p) f n (q+1) (O.ι ≫ s)
        (by simpa only [Category.assoc] using onOpen)
      intro Z _ _ u _ d c _ hc dim _ r degree
      have : SmoothOfRelativeDimension d ((u ≫ f) ≫ p) := by rw [Category.assoc]; infer_instance
      exact ih r (by omega) (u ≫ f) d (by omega)

end DimensionGrowth.Fourier
