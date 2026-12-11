/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBlockVector
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBlockCharts

/-! The frequency fibre of the dot-product kernel over an affine test
algebra. The compact integral on the fibre has the specialized linear phase. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] {A R : Type} [CommRing A] [CommRing R]
    [Algebra k A] [Algebra k R] [Algebra A R] [IsScalarTower k A R] {m : ℕ} (w : Fin m → R)
local notation "V" S:arg => MvPolynomial (Fin m) S
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f))
local notation "str" S:arg => Spec.map (CommRingCat.ofHom (MvPolynomial.C : S →+* V S))
local notation "ev" => (MvPolynomial.aeval w : V A →ₐ[A] R).restrictScalars k
local notation "ext" => MvPolynomial.mapAlgHom (σ := Fin m) (ev)
local notation "base" => MvPolynomial.mapAlgHom (σ := Fin m) (IsScalarTower.toAlgHom k A R)

/-- The value of the pairing as a polynomial on the input fibre. -/
@[expose] def frequencyLinearForm : V R :=
  ∑ i, MvPolynomial.X i * MvPolynomial.C (w i)

theorem frequencyFibre_square :
    IsPullback (sp (ext)) (str R) (blockProjection A m) (sp (ev)) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _
    (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map (ev).toRingHom (Fin m))).flip

theorem frequencyFibre_pair : (ext) (blockPair A m) = frequencyLinearForm w := by
  simp [frequencyLinearForm,blockPair,MvPolynomial.mapAlgHom_apply]

theorem frequencyFibre_input : (sp (ext)) ≫ (sp (blockInput k A m)) = sp (base) := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    change MvPolynomial.map (ev).toRingHom (MvPolynomial.map MvPolynomial.C (MvPolynomial.C c)) = _
    simp
  · intro i
    change MvPolynomial.map (ev).toRingHom (MvPolynomial.map MvPolynomial.C (MvPolynomial.X i)) = _
    simp

variable [Fintype k] (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "P" f:arg => etaleModuleDerivedInverseImagePlus.{0,0} Λ f
local notation "T" s:arg => affineFourierTwist k Λ ψ B o s
local notation "Cpt" f:arg j:arg => derivedLowerShriek.{0,0} f j Λ
local notation "G" => blockIntegrand k A m Λ ψ B o
local notation "sq" => frequencyFibre_square k (A := A) w

/-- On the fibre the original input is extended in its coefficients and
twisted by the linear form with the prescribed frequencies. -/
def frequencyFibre_integrand (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ (Spec (.of (V A))))) :
    (P (sp (ext))).obj ((G).obj K) ≅ (T (frequencyLinearForm w)).obj ((P (sp (base))).obj K) := by
  let e := (affineFourierTwist_pullback k Λ ψ B o (ext) (blockPair A m)).app ((P (sp (blockInput k A m))).obj K)
  let i := ((etaleModuleDerivedInverseImagePlusCompIsoAny Λ (sp (ext)) (sp (blockInput k A m))).app K).symm ≪≫
    eqToIso (congrArg (fun g => (P g).obj K) (frequencyFibre_input k (A := A) w))
  exact e ≪≫ eqToIso (by rw [frequencyFibre_pair]; rfl) ≪≫ (T (frequencyLinearForm w)).mapIso i

/-- Compact base change for the Fourier integral at an arbitrary affine
frequency family, with the specialized phase and the pulled-back input. -/
def frequencyFibre_compact (j : CompactificationOf (Over.mk (blockProjection A m)))
    (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ (Spec (.of (V A))))) :
    (P (sp (ev))).obj ((Cpt (blockProjection A m) j).obj ((G).obj K)) ≅
      (Cpt (str R) (j.baseChange (sq))).obj ((T (frequencyLinearForm w)).obj ((P (sp (base))).obj K)) :=
  (isoOfIsTorsionPlusι (derivedLowerShriekBaseChangeIso Λ (sq) j)).app _ ≪≫
    (Cpt (str R) _).mapIso (frequencyFibre_integrand k w Λ ψ B o K)

end DimensionGrowth.Fourier
