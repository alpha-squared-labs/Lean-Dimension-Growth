/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Convolution.FourierConvolutionFibre

/-! Ring coordinates of every affine pair of outer vectors. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.Blowup
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] (m : ℕ) {A : Type} [CommRing A]
local notation "π" => fourierVectorBase k m
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "p₁" => pullback.fst (π) (π)
local notation "p₂" => pullback.snd (π) (π)

/-- The ring-valued coordinates of an affine test map to vector space. -/
def vectorTestCoordinates (v : Spec (.of A) ⟶ (V)) (i : Fin m) : A :=
  (Spec.preimage v).hom (MvPolynomial.X i)

variable [Algebra k A]
local notation "ev" x => Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k A) x))

/-- An affine point of the vector scheme over k is evaluation at its coordinates. -/
theorem vectorTest_recover (v : Spec (.of A) ⟶ (V)) (base : v ≫ (π) = Spec.algebraMap k A) :
    (ev (vectorTestCoordinates k m v)) = v := by
  let φ := Spec.preimage v
  have eq : (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin m) k))) ≫ φ = CommRingCat.ofHom (algebraMap k A) := by
    apply Spec.map_injective
    rw [Spec.map_comp]
    simpa only [φ, Spec.map_preimage] using base
  refine Eq.trans ?_ (Spec.map_preimage v)
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change MvPolynomial.eval₂Hom (algebraMap k A) (vectorTestCoordinates k m v) = φ.hom
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [MvPolynomial.eval₂Hom_C]
    exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) c).symm
  · intro i
    rw [MvPolynomial.eval₂Hom_X']
    rfl

/-- Every affine pair of Fourier variables is the pair of its two coordinate tuples. -/
theorem vectorOuterPair_recover (b : Spec (.of A) ⟶ pullback (π) (π)) (base : b ≫ (p₁) ≫ (π) = Spec.algebraMap k A) :
    vectorOuterPair k m (vectorTestCoordinates k m (b ≫ (p₁))) (vectorTestCoordinates k m (b ≫ (p₂))) = b := by
  apply pullback.hom_ext
  · rw [vectorOuterPair,pullback.lift_fst]
    exact vectorTest_recover k m _ (by simpa only [Category.assoc] using base)
  · rw [vectorOuterPair,pullback.lift_snd]
    exact vectorTest_recover k m _ (by simpa only [Category.assoc,pullback.condition] using base)

end DimensionGrowth.Fourier
