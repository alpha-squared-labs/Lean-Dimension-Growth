/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricBaseChangeTransform
import StacksFrontier.AlgebraicGeometry.ProjBaseChange.Chart
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.IntegralTransform

/-! The geometric Fourier transform on the actual coordinate space over an
extension field, with the original finite-field Artin–Schreier character. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

variable (k : Type) [Field k] (Ω : Type) [Field Ω] [Algebra k Ω] (m : ℕ)
local notation "g" => Spec.algebraMap k Ω
local notation "π" K:arg => fourierVectorBase K m
local notation "V" K:arg => Spec (.of (MvPolynomial (Fin m) K))

/-- Scalar extension on the standard coordinate spaces, with each coordinate fixed. -/
abbrev fourierFieldBaseMap : (V Ω) ⟶ (V k) := Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap k Ω)))
local notation "v" => fourierFieldBaseMap k Ω m
local notation "r" => pullback.fst (π k) (g)

/-- The standard affine-coordinate models for both fields form a Cartesian square. -/
theorem fourierFieldBaseMap_isPullback : IsPullback (v) (π Ω) (π k) (g) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map (algebraMap k Ω) (Fin m))).flip
local notation "sq" => fourierFieldBaseMap_isPullback k Ω m
local notation "e" => (sq).isoPullback

variable [Fintype k] (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "D" f:arg => etaleModuleDerivedInverseImagePlus.{0,0} Λ f
local notation "C" K:arg => DerivedCategory.Plus (EtaleModules.{0,0} Λ (V K))

/-- Geometric Fourier on `Aᵐ_Ω`, transporting the actual kernel integral from
the Cartesian product. This is defined on all bounded-below complexes over Ω. -/
def fieldVectorFourierTransform (j : CompactificationOf (Over.mk (fourierVectorBase k m))) : (C Ω) ⥤ (C Ω) :=
  (D (e).inv) ⋙ (geometricVectorFourierTransform k m Λ ψ B o j (g)) ⋙ (D (e).hom)

/-- On the polynomial coordinates, the geometric normalized transform of a
pulled-back complex is the pullback of its arithmetic normalized transform. -/
def normalizedVectorFourier_fieldBaseChange (j : CompactificationOf (Over.mk (fourierVectorBase k m))) (K : C k) :
    (D (v)).obj ((normalizedVectorTransform k m Λ ψ B o j).obj K) ≅
      (fieldVectorFourierTransform k Ω m Λ ψ B o j).obj ((D (v)).obj K) := by
  let E := (normalizedVectorTransform k m Λ ψ B o j).obj K
  let a : (D (v)).obj E ≅ (D (e).hom).obj ((D (r)).obj E) :=
    eqToIso (by rw [(sq).isoPullback_hom_fst]) ≪≫ (etaleModuleDerivedInverseImagePlusCompIsoAny Λ (e).hom (r)).app E
  let b : (D (r)).obj K ≅ (D (e).inv).obj ((D (v)).obj K) :=
    eqToIso (by rw [(sq).isoPullback_inv_fst]) ≪≫ (etaleModuleDerivedInverseImagePlusCompIsoAny Λ (e).inv (v)).app K
  exact a ≪≫ (D (e).hom).mapIso (normalizedVectorFourier_geometricBaseChange k m Λ ψ B o j (g) K ≪≫ (geometricVectorFourierTransform k m Λ ψ B o j (g)).mapIso b)

end DimensionGrowth.Fourier
