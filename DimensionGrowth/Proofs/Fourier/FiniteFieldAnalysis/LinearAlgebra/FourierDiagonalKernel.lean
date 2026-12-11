/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Convolution.FourierConvolutionFibre
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierInversionKernel

/-! The actual sum kernel restricts to the tensor unit on the entire fibre
of any antidiagonal pair of vectors, including over nonreduced bases. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.Blowup Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable (k Λ : Type) [Field k] [Fintype k] [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "L" => affineLineArtinSchreierSheaf k Λ ψ B o
local instance (X : Scheme.{0}) : HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) := hasSheafifyEtale X Λ
variable (A : Type) [CommRing A] [Algebra k A]

/-- On any affine k-scheme, pulling the Artin–Schreier sheaf back by the
zero polynomial gives the actual tensor unit. -/
theorem affinePhase_zeroSheaf :
    Nonempty ((etaleModuleInverseImage.{0,0} Λ (Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (0 : A)).toRingHom))).obj (L) ≅
      𝟙_ (EtaleModules.{0,0} Λ (Spec (.of A)))) := by
  let t : MvPolynomial (Fin 0) k →+* A := MvPolynomial.eval₂Hom (algebraMap k A) Fin.elim0
  let φ := Polynomial.aeval (R := k) (0 : MvPolynomial (Fin 0) k)
  have eq : Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (0 : A)).toRingHom) =
      Spec.map (CommRingCat.ofHom t) ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro b
      change Polynomial.aeval (0 : A) (Polynomial.C b) = t (φ (Polynomial.C b))
      simp only [φ,t,Polynomial.aeval_C,MvPolynomial.algebraMap_eq,MvPolynomial.eval₂Hom_C]
    · change Polynomial.aeval (R := k) (0 : A) Polynomial.X = t (φ Polynomial.X)
      simp [φ]
  exact nonempty_etaleModuleInverseImage_artinSchreierLevelSheaf_iso_tensorUnit (k := k)
    (g := Polynomial.X) (φ := φ) (Λ := Λ) (ψ := ψ) (B := B)
    (hX := schemeSizeBelow_spec_polynomial k B) (hX' := schemeSizeBelow_spec_mvPolynomial k B (Fin 0))
    (e := Spec.map (CommRingCat.ofHom t)) (c := 0) (hc := by simp [φ,zero_pow Fintype.card_ne_zero])
    (hh := eq) (p₀ := o) (y := affineSpaceOrigin k (Fin 0)) (hy := affineSpaceOrigin_map k _ (by simp [φ]))

variable (m : ℕ)
local notation "p" => Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (Fin m) A))
local notation "f" => vectorConvolutionPhase k m
local notation "s" => Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) (0 : MvPolynomial (Fin m) A)).toRingHom)

/-- Over every antidiagonal pair, the restricted convolution sheaf is the
unit on affine m-space over the whole parameter scheme. -/
theorem vectorConvolution_diagonalUnit (x : Fin m → A) :
    ∃ a : Spec (.of (MvPolynomial (Fin m) A)) ⟶ _, IsPullback a (p) (vectorOuterProjection k m) (vectorOuterPair k m x (-x)) ∧
      Nonempty ((etaleModuleInverseImage.{0,0} Λ a).obj ((etaleModuleInverseImage.{0,0} Λ (f)).obj (L)) ≅
        𝟙_ (EtaleModules.{0,0} Λ (Spec (.of (MvPolynomial (Fin m) A))))) := by
  obtain ⟨a,sq,h⟩ := vectorConvolution_affinePhase k m x (-x)
  have hzero : a ≫ (f) = (s) := by simpa using h
  exact ⟨a,sq,⟨((etaleModuleInverseImageCompIso Λ a (f)).app (L)).symm ≪≫
    eqToIso (by rw [hzero]) ≪≫ (affinePhase_zeroSheaf k Λ ψ B o (MvPolynomial (Fin m) A)).some⟩⟩

end DimensionGrowth.Fourier
