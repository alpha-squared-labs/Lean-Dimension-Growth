/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierWittCharacter
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzWittCharacterOrderIso
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderFiniteLevels
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierSheafBaseChange
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzWittCharacterLevels

/-! The binary coefficient order of the given complex character and the finite
Fourier kernel at every positive Witt precision. The isomorphisms compare
the original character sheaves before taking any compact cohomology. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
  EtaleLinearHom BettiPhaseGraph Katz Stacks.ArtinSchreier Stacks.EtaleCohomology
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {ι : Coeff →+* ℂ} {ψ : AddChar k ℂ}
    (c : FiniteCharacterResidue ι ψ) (odd : ringChar k ≠ 2)
local instance : Algebra ℤ_[2] (WittVector 2 c.S) := (wittBinaryHom c.S).toAlgebra

/-- At precision r+1 the original coefficient order and the Witt model are
isomorphic by reduction of the same integral algebra equivalence. -/
@[expose] def fourierWittOrderLevel (r : ℕ) :
    characterOrderLevel ι ψ (r+1) ≃+* wittCharacterLevel c.S r :=
  Ideal.quotientEquiv _ _ (c.wittOrderEquiv odd).toRingEquiv (by
    rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_ofNat])

/-- The actual coefficient homomorphism out of the universal character ring
at positive precision. -/
@[expose] def originalFourierWittMap (r : ℕ) : Level k (r+1) →+* wittCharacterLevel c.S r :=
  (fourierWittOrderLevel c odd r).toRingHom.comp (orderLevelMap ι ψ (r+1))

theorem originalFourierWittMap_value (r : ℕ) (a : k) :
    originalFourierWittMap c odd r (universal k (ZMod (2^(r+1))) a) = wittLevelCharacter c.S r c.character a := by
  rw [originalFourierWittMap, RingHom.comp_apply, orderLevelMap_universal]
  change Ideal.Quotient.mk _ (c.wittOrderEquiv odd ((characterOrderMap ι ψ) (universal k ℤ_[2] a))) = _
  rw [c.wittOrderEquiv_value]
  rfl

/-- The level identifications preserve all transitions of the original tower. -/
theorem originalFourierWittMap_reduce {r t : ℕ} (le : r ≤ t) :
    (originalFourierWittMap c odd r).comp (reduce k (Nat.succ_le_succ le)) =
      (wittCharacterReduce c.S le).comp (originalFourierWittMap c odd t) := by
  rw [originalFourierWittMap, originalFourierWittMap, RingHom.comp_assoc, orderLevelMap_reduce]
  apply RingHom.ext
  intro x
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (orderLevelMap ι ψ (t+1) x)
  simp only [RingHom.comp_apply]
  rw [← hb]
  rfl

/-- On the original affine scheme, extending the universal character sheaf to
the specified Witt level gives its actual Witt-character sheaf. -/
def originalFourierWittSheafIso {A : Type} [CommRing A] [Algebra k A]
    (g : A) (et : Algebra.Etale A (Cover k g)) (r : ℕ) :
    (extendCoeff (Spec (.of A)) (originalFourierWittMap c odd r)).obj
        (characterSheaf g et (universal k (ZMod (2^(r+1))))) ≅
      characterSheaf g et (wittLevelCharacter c.S r c.character) :=
  asIso (extendSheafMap _ (changeCharacterSheaf _ g et _ _ (originalFourierWittMap_value c odd r)))

/-- At any geometric base point the same change of coefficients identifies
the monodromy of the two finite Fourier kernels. -/
theorem originalFourierWittMonodromy {A : Type} [CommRing A] [Algebra k A]
    [ConnectedSpace (Spec (.of A))] (g : A) (x : GeometricPoint (Spec (.of A)))
    (o : (finiteEtaleFiberFunctor x).obj (cover k A g)) (r : ℕ)
    (σ : EtaleFundamentalGroup (Spec (.of A)) x) :
    originalFourierWittMap c odd r
      (artinSchreierCharacter k A g (universal k (ZMod (2^(r+1)))) x o σ : Level k (r+1)) =
      (artinSchreierCharacter k A g (wittLevelCharacter c.S r c.character) x o σ :
        wittCharacterLevel c.S r) := by
  rw [artinSchreierCharacter_apply, artinSchreierCharacter_apply, originalFourierWittMap_value]

/-- The character on the quotient of its own binary coefficient order. -/
@[expose] def originalOrderCharacter (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r : ℕ) :
    AddChar k (characterOrderLevel ι ψ (r+1)) :=
  (orderLevelMap ι ψ (r+1)).toMonoidHom.compAddChar (universal k (ZMod (2^(r+1))))

include c odd in
theorem originalOrderCharacter_sum (nt : ψ ≠ 1) (r : ℕ) :
    ∑ a : k, originalOrderCharacter ι ψ r a = 0 := by
  apply (fourierWittOrderLevel c odd r).injective
  rw [RingEquiv.map_sum, RingEquiv.map_zero]
  change ∑ a : k, originalFourierWittMap c odd r (universal k (ZMod (2^(r+1))) a) = 0
  simp only [originalFourierWittMap_value]
  exact fourierWittCharacter_sum k c.S c.character r (c.character_ne_one nt)

include c odd in
theorem originalOrder_cardUnit (r : ℕ) : IsUnit (Fintype.card k : characterOrderLevel ι ψ (r+1)) := by
  simpa only [map_natCast] using (fourierWittLevel_cardUnit k c.S r odd).map (fourierWittOrderLevel c odd r).symm.toRingHom

attribute [local instance] HasDerivedCategory.standard
local notation "ModAt" r:arg => EtaleModules.{0,0} (characterOrderLevel ι ψ (r+1)) (Spec (.of (Polynomial k)))

include odd in
set_option maxHeartbeats 900000 in
/-- On its original coefficient order, the twice-normalized line transform
for a nontrivial complex character preserves each ordinary cohomological gap. -/
theorem normalizedOriginalOrderLineSquare_vanishes (nt : ψ ≠ 1) (r : ℕ)
    (B : BigEtaleSite.{0}) (j : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (jQ : CompactificationOf (Over.mk (tripleProduct₂₃ (affineLineStructureMap k) (affineLineStructureMap k)
      (affineLineStructureMap k) ≫ pullback.snd (affineLineStructureMap k) (affineLineStructureMap k))))
    (X : DerivedCategory.Plus (ModAt r)) (a : ℤ) (n : ℕ) (lo : X.IsGE a) (hi : X.IsLE (a+n))
    (hc : ∀ q, a ≤ q → q ≤ a+n → IsConstructibleEtaleModule (characterOrderLevel ι ψ (r+1))
      ((DerivedCategory.Plus.homologyFunctor (ModAt r) q).obj X))
    (i : ℤ) (van : IsZero ((DerivedCategory.Plus.homologyFunctor (ModAt r) i).obj X)) :
    IsZero ((DerivedCategory.Plus.homologyFunctor (ModAt r) i).obj
      ((normalizedLineTransform k (characterOrderLevel ι ψ (r+1)) (originalOrderCharacter ι ψ r) B (fourierOriginLift k) j).obj
        ((normalizedLineTransform k (characterOrderLevel ι ψ (r+1)) (originalOrderCharacter ι ψ r) B (fourierOriginLift k) j).obj X))) := by
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  let c := finiteCharacterResidue ι ψ
  exact normalizedLineSquare_vanishes k (characterOrderLevel ι ψ (r+1)) (originalOrderCharacter ι ψ r) B (fourierOriginLift k) j jQ
    (originalOrderCharacter_sum c odd nt r) (originalOrder_cardUnit c odd r) X a n lo hi hc i van

end DimensionGrowth.Fourier
