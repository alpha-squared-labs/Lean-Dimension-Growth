/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericSmoothPair
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiKummerCoverTrivialization
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedResidual
import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientTensorChange

/-! Reduction modulo two on the small étale site of the original chart. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
namespace DimensionGrowth.RatioLeray
open EtaleLinearHom BettiPhaseGraph DimensionGrowth.Fourier ArtinSchreierTwist
attribute [local instance] Sheaf.monoidalCategory
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

/-- On the small coefficient site, an arbitrary invertible Kummer factor
in the original signed tensor becomes trivial at first binary precision. -/
theorem signedResidual_smallAdditive {k K A R Λ : Type} [Field k] [Fintype k]
    [Field K] [IsAlgClosed K] [CommRing A] [Nontrivial A] [Algebra k A] [Algebra K A]
    [ConnectedSpace (Spec (.of A))] [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))]
    [CommRing R] [CommRing Λ] [Finite Λ] (h : R →+* Λ) (u : A) (unit : IsUnit u) (two : IsUnit (2:K))
    (et : Algebra.Etale A (KummerSign.Cover u)) (zero : (2:Λ) = 0) (r : A) (χ : AddChar k Λ) :
    let F := characterSheaf r (finiteEtale_fibre k A r).1 χ
    Nonempty (F ⊗ (extendCoeff (Spec (.of A)) h).obj (KummerSign.signSheaf u et R) ≅ F) := by
  intro F
  let V := Spec (.of A)
  let J := V.smallEtaleTopology
  let E := extendCoeff V h
  let e₀ := ModuleCat.extendScalars.{0,0,0} h
  have twoA : IsUnit (2:A) := by simpa only [map_ofNat] using two.map (algebraMap K A)
  let et₁ := (KummerSign.cover_finiteEtale (1:A) isUnit_one twoA).1
  obtain ⟨same⟩ := signedCoefficient_modTwo_unitIso h u unit twoA et zero r χ
  let lift := sheafCompose J (ModuleCat.uliftFunctor.{1,0} Λ)
  let a : F ⊗ E.obj (KummerSign.signSheaf u et R) ≅ F ⊗ E.obj (KummerSign.signSheaf (1:A) et₁ R) :=
    lift.preimageIso same
  let c : E.obj (𝟙_ (ModSheaf V R)) ≅ 𝟙_ (ModSheaf V Λ) :=
    E.mapIso (Sheaf.tensorUnitIsoConstantSheaf J (ModuleCat.{0} R)) ≪≫
    extendSheafification (X:=V) h ((Functor.const _).obj (𝟙_ (ModuleCat.{0} R))) ≪≫
    (presheafToSheaf J (ModuleCat.{0} Λ)).mapIso ((Functor.compConstIso _ e₀).symm.app _) ≪≫
    (constantSheaf J (ModuleCat.{0} Λ)).mapIso (Functor.Monoidal.εIso e₀).symm ≪≫
    (Sheaf.tensorUnitIsoConstantSheaf J (ModuleCat.{0} Λ)).symm
  let s := KummerSign.signSheaf_squareUnit K two (1:A) et₁ R 1 (by simp)
  exact ⟨a ≪≫ (Iso.refl F ⊗ᵢ (E.mapIso s ≪≫ c)) ≪≫ ρ_ F⟩

end DimensionGrowth.RatioLeray
