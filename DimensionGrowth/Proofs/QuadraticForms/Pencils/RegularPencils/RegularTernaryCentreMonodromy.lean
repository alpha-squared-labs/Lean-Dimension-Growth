/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreKummer
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedOrderCharacterSheaf
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedArithmeticMonodromy
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedOrderCharacterSheaf

/-! An automorphism acting by the geometric square-root sign on the
actual signed coefficient, at every coefficient precision. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.RegularTernaryCentre
open BettiPhaseGraph ArtinSchreierTwist.SchemeMonodromy KummerSign
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A F Ω : Type} [CommRing A] [Nontrivial A] [Field F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    [ConnectedSpace (Spec (.of A))] (j : A →+* F) (u : A) (hu : IsUnit u) (two : IsUnit (2:A))
local notation "f" => (algebraMap F Ω).comp j
local notation "z" => basePoint (f)
local notation "Y" => squareRootEtaleCover u hu two
local notation "src" τ:arg => Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (AlgEquiv.toRingEquiv τ)).op

omit [Nontrivial A] [ConnectedSpace (Spec (.of A))] in
/-- An automorphism over the residue field fixes the given geometric point. -/
theorem sourceAut_over (τ : Ω ≃ₐ[F] Ω) : (src τ).hom ≫ (z).hom = (z).hom := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ τ.commutes (j a)))

/-- The action on the two lifts of the original étale cover is the
transposition if the field automorphism negates one square root. -/
theorem squareRootSign_of_genericFlip (τ : Ω ≃ₐ[F] Ω) (v : Ω) (root : v^2 = (f) u) (flip : τ v = -v) :
    squareRootSign u hu two (z) ((z).sourceAutElement (src τ) (sourceAut_over j τ)) = -1 := by
  let s := (z).sourceAutElement (src τ) (sourceAut_over j τ)
  let e := squareRootFibreEquiv u hu two (z)
  let γ := (s.asIso.app (Y)).toEquiv
  have val : (Spec.preimage (z).hom).hom = (f) := congrArg CommRingCat.Hom.hom (Spec.preimage_map _)
  have nz := (hu.map (Spec.preimage (z).hom).hom).ne_zero
  have odd : (2:Ω) ≠ 0 := by simpa only [map_ofNat] using (two.map (f)).ne_zero
  have act (t : (finiteEtaleFiberFunctor (z)).obj (Y)) : (e (γ t)).val = ((-1:ℤ):Ω) * (e t).val := by
    have maps : Spec.preimage (γ t).val = Spec.preimage t.val ≫ CommRingCat.ofHom τ.toRingHom := by
      apply Spec.map_injective
      rw [Spec.map_preimage,Spec.map_comp,Spec.map_preimage]
      rfl
    have moved := congrArg (fun h ↦ CommRingCat.Hom.hom h (AdjoinRoot.root (equation u))) maps
    change (e (γ t)).val = τ (e t).val at moved
    have sq := (e t).property.trans ((DFunLike.congr_fun val u).trans root.symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with pos | neg
    · simpa only [moved,pos,flip,Int.cast_neg,Int.cast_one,neg_one_mul]
    · simpa only [moved,neg,map_neg,flip,Int.cast_neg,Int.cast_one,neg_one_mul,neg_neg]
  let := finiteFibre (z) (Y)
  apply Units.ext
  exact sign_of_two_roots nz odd e γ (-1) (Or.inr rfl) act

variable {k : Type} [Field k] [Fintype k] [Algebra k A]

/-- A single geometric loop acts by minus one for all phases,
coefficients and additive characters. Its odd power clears the additive
torsor without changing the quadratic sign. -/
theorem signedCharacters_of_genericFlip (τ : Ω ≃ₐ[F] Ω) (v : Ω) (root : v^2 = (f) u) (flip : τ v = -v)
    (odd : ringChar k ≠ 2) :
    ∃ g : EtaleFundamentalGroup (Spec (.of A)) (z), ∀ (r : A) (S : Type) [CommRing S] (χ : AddChar k S),
      signedFiniteCharacter u hu two r χ (z) g = -1 := by
  let g := (z).sourceAutElement (src τ) (sourceAut_over j τ)
  have neg := squareRootSign_of_genericFlip j u hu two τ v root flip
  refine ⟨g ^ Fintype.card k, fun r S _ χ ↦ ?_⟩
  let T := (torsorCover k A r).character (z) (fibreLift (k:=k) r (z))
  have clear : T (g ^ Fintype.card k) = 1 := by
    rw [map_pow]
    simpa only [Fintype.card_congr (Multiplicative.toAdd : Multiplicative k ≃ k)] using pow_card_eq_one (x := T g)
  have sg : squareRootSign u hu two (z) (g ^ Fintype.card k) = -1 := by
    rw [map_pow, show squareRootSign u hu two (z) g = -1 from neg]
    exact (Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two odd)).neg_one_pow
  apply Units.ext
  change (artinSchreierCharacter k A r χ (z) (fibreLift (k:=k) r (z)) (g^Fintype.card k) : S) *
    ((squareRootSign u hu two (z) (g^Fintype.card k) : ℤ) : S) = _
  rw [artinSchreierCharacter_apply,show (torsorCover k A r).character (z) (fibreLift (k:=k) r (z)) _ = 1 from clear,sg]
  simp

end DimensionGrowth.RegularTernaryCentre
