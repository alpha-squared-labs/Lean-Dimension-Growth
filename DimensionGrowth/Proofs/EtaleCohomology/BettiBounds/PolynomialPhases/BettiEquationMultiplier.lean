/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderTraceCharacter
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCompactCharacterRetract
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.RelativeKernelVanishing
public import TauCeti.AlgebraicGeometry.Pullback.SpecMap

/-! The complement-of-the-zero-locus step of Katz, *Sums of Betti Numbers
in Arbitrary Characteristic*, Lemma 13. When one multiplier has invertible
slope, its entire affine-linear phase is a relative affine-line coordinate.
The relative compactly supported direct image vanishes at every dyadic level. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry Polynomial
open Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
variable (L : Type) [Field L] [Fintype L] [Algebra k L]

theorem integralTraceCharacter_nontrivial (nt : ψ ≠ 1) : integralTraceCharacter ι ψ L ≠ 1 := by
  obtain ⟨x,hx⟩ := AddChar.ne_one_iff.mp (twoAdicLift_ne_one ι nt)
  obtain ⟨y,hy⟩ := Algebra.trace_surjective k L x
  refine AddChar.ne_one_iff.mpr ⟨y,fun h ↦ hx ?_⟩
  rw [← hy, ← integralTraceCharacter_value ι ψ L y, h]
  rfl

/-- Reducing the zero sum in the character order includes the zero ring
at level zero and does not require a domain at positive finite precision. -/
theorem orderTraceCharacterLevel_sum (n : ℕ) (nt : ψ ≠ 1) :
    ∑ a : L, orderTraceCharacterLevel ι ψ L n a = 0 := by
  let q := Ideal.Quotient.mk (Ideal.span ({(2 : ↥(characterOrder ι ψ))} : Set _) ^ n)
  change ∑ a : L, q (integralTraceCharacter ι ψ L a) = 0
  rw [← map_sum, AddChar.sum_eq_zero_of_ne_one (integralTraceCharacter_nontrivial ι ψ L nt), map_zero]

theorem orderTraceLevel_cardUnit (n : ℕ) (odd : ringChar k ≠ 2) :
    IsUnit (Fintype.card L : characterOrderLevel ι ψ n) := by
  rw [Module.card_eq_pow_finrank (K := k) (V := L), Nat.cast_pow]
  apply IsUnit.pow
  simpa only [map_natCast] using ((ArtinSchreierTwist.level_card_isUnit (k := k) n odd).map (orderLevelMap ι ψ n))

section Geometry
variable {F S : Type} [CommRing F] [CommRing S] [Algebra F S]

/-- Over the parameter ring the chosen equation is the slope and the
constant contains the original phase and all other multiplier terms. -/
def multiplierPhaseMap (a b : S) : Spec (.of S[X]) ⟶ Spec (.of F[X]) :=
  Spec.map (CommRingCat.ofHom (eval₂RingHom (C.comp (algebraMap F S)) (C a * Polynomial.X + C b)))

theorem multiplierPhase_cartesian (a b : S) (ha : IsUnit a) :
    IsPullback (multiplierPhaseMap (F := F) a b) (Spec.algebraMap S S[X])
      (Spec.algebraMap F F[X]) (Spec.algebraMap F S) := by
  let := ha.invertible
  let e := algEquivCMulXAddC a b
  let i := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  apply (TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial F S).of_iso' i (.refl _) (.refl _) (.refl _)
  · simp only [Iso.refl_hom, Category.comp_id]
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext x
    · simp [e, algEquivCMulXAddC_apply]
    · simp [e, algEquivCMulXAddC_apply]
  · simp only [Iso.refl_hom, Category.comp_id]
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (fun x ↦ e.commutes x)))
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]

end Geometry

local notation "Rₙ" n:arg => characterOrderLevel ι ψ n
variable {S : Type} [CommRing S] [Algebra L S]

/-- The relative compactly supported complex on the multiplier line
vanishes even with another finite-stalk coefficient sheaf from the base. -/
theorem multiplierPhase_compact_vanish (n : ℕ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (a b : S) (ha : IsUnit a) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin L)).obj (cover L (Polynomial L) Polynomial.X))
    (j : CompactificationOf (Over.mk (affineLineStructureMap L)))
    (G : EtaleModules.{0,0} (Rₙ n) (Spec (.of S)))
    (hG : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (w : Spec (.of Ω) ⟶ Spec (.of S)),
      Finite ((etaleModuleGlobalSections.{0,0} (Rₙ n) (Spec (.of Ω))).obj
        ((etaleModuleInverseImage.{0,0} (Rₙ n) w).obj G))) :
    IsZero ((derivedLowerShriek.{0,0} (Spec.algebraMap S S[X])
        (j.baseChange (multiplierPhase_cartesian (F := L) a b ha)) (Rₙ n)).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((etaleModuleInverseImage.{0,0} (Rₙ n) (Spec.algebraMap S S[X])).obj G ⊗
          (etaleModuleInverseImage.{0,0} (Rₙ n) (multiplierPhaseMap (F := L) a b)).obj
            (affineLineArtinSchreierSheaf L (Rₙ n) (orderTraceCharacterLevel ι ψ L n) B o)))) :=
  isZero_derivedLowerShriek_inverseImage_tensor_affineLineArtinSchreierSheaf L (Rₙ n)
    (orderTraceCharacterLevel ι ψ L n) B o (orderTraceCharacterLevel_sum ι ψ L n nt)
    (orderTraceLevel_cardUnit ι ψ L n odd) j _ (multiplierPhase_cartesian a b ha) G hG

end DimensionGrowth.BettiPhaseGraph
