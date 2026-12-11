/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizedLine
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! The normalized square for nontrivial characters over binary residue fields. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable (k : Type) [Field k] [Fintype k]

/-- The zero of the Artin–Schreier cover over the geometric origin. -/
@[expose] def fourierOriginLift :
    (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X) := by
  let ε := Polynomial.eval₂RingHom (algebraMap k (AlgebraicClosure k)) 0
  have eq : (poly k (Polynomial.X : Polynomial k)).eval₂ ε 0 = 0 := by
    simp [poly, ε, Fintype.card_ne_zero]
  refine ⟨Spec.map (CommRingCat.ofHom (AdjoinRoot.lift ε 0 eq)), ?_⟩
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (AdjoinRoot.lift_comp_of eq))

/-- The order of the base field is a unit at binary coefficient characteristic. -/
theorem fourierBinary_cardUnit (Λ : Type) [Field Λ] [CharP Λ 2] (odd : ringChar k ≠ 2) :
    IsUnit (Fintype.card k : Λ) := by
  apply IsUnit.mk0 _
  intro zero
  have dvd : 2 ∣ Fintype.card k := (CharP.cast_eq_zero_iff Λ 2 _).mp zero
  have parity := FiniteField.odd_card_of_char_ne_two odd
  omega

/-- The root coordinate of the chosen point over the origin is zero. -/
theorem fourierOriginLift_root : fiberRoot (fourierOriginLift k) = 0 := by
  unfold fiberRoot fiberRingHom fourierOriginLift
  rw [Spec.preimage_map]
  simp only [CommRingCat.hom_ofHom, AdjoinRoot.lift_root]

variable (Λ : Type) [Field Λ] [Finite Λ] [CharP Λ 2] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
local notation "A₀" => EtaleModules.{0,0} Λ (Spec (.of (Polynomial k)))
local notation "p" => affineLineStructureMap k
variable (j : CompactificationOf (Over.mk (affineLineStructureMap k)))

set_option maxHeartbeats 900000 in
/-- Over a binary residue field and an odd base, a nontrivial additive character
suffices for the normalized square to preserve every gap of a bounded
constructible complex. The kernel uses the zero lift of the origin. -/
theorem normalizedResidualLineSquare_vanishes (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (X : DerivedCategory.Plus (A₀)) (a : ℤ) (n : ℕ) (lo : X.IsGE a) (hi : X.IsLE (a+n))
    (hc : ∀ q, a ≤ q → q ≤ a+n → IsConstructibleEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor (A₀) q).obj X))
    (jQ : CompactificationOf (Over.mk (tripleProduct₂₃ (p) (p) (p) ≫ pullback.snd (p) (p))))
    (i : ℤ) (van : IsZero ((DerivedCategory.Plus.homologyFunctor (A₀) i).obj X)) :
    IsZero ((DerivedCategory.Plus.homologyFunctor (A₀) i).obj
      ((normalizedLineTransform k Λ ψ B (fourierOriginLift k) j).obj
        ((normalizedLineTransform k Λ ψ B (fourierOriginLift k) j).obj X))) :=
  normalizedLineSquare_vanishes k Λ ψ B (fourierOriginLift k) j jQ
    (AddChar.sum_eq_zero_of_ne_one nt) (fourierBinary_cardUnit k Λ odd) X a n lo hi hc i van

end DimensionGrowth.Fourier
