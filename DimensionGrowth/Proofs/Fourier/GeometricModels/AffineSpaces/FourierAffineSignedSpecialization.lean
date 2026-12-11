/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierNativeCellCoefficient

/-! Affine specialization of a signed coefficient, keeping the integral
quadratic chart and allowing different presentations of the sign line. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory Sheaf.braidedCategory
  isMonoidal_W_etaleModules
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k U T A D D' Λ : Type} [Field k] [Fintype k] [CommRing U] [CommRing T] [CommRing A]
    [Nontrivial T] [Nontrivial A] [Algebra k T] [Algebra k A]
    [CommRing D] [CommRing D'] [CommRing Λ] [Finite Λ]
    (q : D →+* Λ) (q' : D' →+* Λ) (g : U →+* T) (h : T →ₐ[k] A) (u : U)
    (et : Algebra.Etale U (KummerSign.Cover u)) (e₁ : Algebra.Etale T (KummerSign.Cover (g u)))
    (e₂ : Algebra.Etale A (KummerSign.Cover (h (g u)))) (r : T) (χ : AddChar k Λ)
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f

/-- The pulled-back coefficient is the signed sheaf of the specialized
functions, for either coefficient-ring presentation of the quadratic sign. -/
def finiteSigned_specializationIso :
    (I (sp h.toRingHom)).obj (finiteEtaleSignedCoefficient q (g u) e₁ r χ) ≅
      finiteEtaleSignedCoefficient q' (h (g u)) e₂ (h r) χ := by
  let B := BigEtaleSite.ofSet (∅ : Set Scheme.{0})
  let o := (nonempty_finiteEtaleFiber_cover k (Polynomial.X : Polynomial k) (affineLineOrigin k)).some
  let L := finiteKummerCoefficient u et Λ
  let F := affineFourierPhase k Λ χ B o r
  let t := h.toRingHom.comp g
  have fac : (sp h.toRingHom) ≫ (sp g) = sp t := by rw [← Spec.map_comp]; rfl
  let sign : (I (sp h.toRingHom)).obj ((I (sp g)).obj L) ≅ (I (sp t)).obj L :=
    (etaleModuleInverseImageCompObjIso Λ (sp h.toRingHom) (sp g) L).symm ≪≫ eqToIso (by rw [fac])
  exact (I (sp h.toRingHom)).mapIso (finiteSigned_cellCoefficientIso q g u et e₁ r χ B o) ≪≫
    etaleModuleInverseImageTensorIso Λ (sp h.toRingHom) _ F ≪≫
    (sign ⊗ᵢ affineFourierPhase_pullback k Λ χ B o h r) ≪≫
    (finiteSigned_cellCoefficientIso q' t u et e₂ (h r) χ B o).symm

end DimensionGrowth.Fourier
