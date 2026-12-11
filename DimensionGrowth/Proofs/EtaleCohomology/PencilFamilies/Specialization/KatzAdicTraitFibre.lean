/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzGeometricTraitFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleAdicSpecialization
public import Mathlib.NumberTheory.Padics.RingHoms

/-! The original ℤℓ-coefficient tower in Katz, Theorem 13, on the
completed trait. All the stalks retain their ℤℓ-module structure. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleSpecialization
set_option quotPrecheck false
variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "A" => ℤ_[ℓ]
local notation "m" => Ideal.span ({(ℓ : A)} : Set A)
local notation "N" n:arg => (coefficientTower ℓ).obj (op n)

/-- The finite quotient in the original coefficient tower has its canonical
additive identification with residues of the same precision. -/
def coefficientTowerResidue (n : ℕ) : (N n) ≃+ ZMod (ℓ ^ (n+1)) :=
  ((Ideal.quotEquivOfEq (show m ^ (n+1) = RingHom.ker (@PadicInt.toZModPow ℓ _ (n+1)) by
    rw [Ideal.span_singleton_pow,PadicInt.ker_toZModPow])).trans
      (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (@PadicInt.toZModPow ℓ _ (n+1))))).toAddEquiv

/-- The residue comparison takes a class to the actual reduction of
its representative in the valuation ring. -/
theorem coefficientTowerResidue_mk (n : ℕ) (a : A) :
    coefficientTowerResidue ℓ n (Ideal.Quotient.mk (m ^ (n+1)) a) = PadicInt.toZModPow (n+1) a := by
  let f := PadicInt.toZModPow (p := ℓ) (n+1)
  have ker : m ^ (n+1) = RingHom.ker f := by rw [Ideal.span_singleton_pow,PadicInt.ker_toZModPow]
  change f.quotientKerEquivOfSurjective (ZMod.ringHom_surjective f)
    (Ideal.quotEquivOfEq ker (Ideal.Quotient.mk _ a)) = f a
  rw [Ideal.quotEquivOfEq_mk,RingHom.quotientKerEquivOfSurjective_apply_mk]

/-- Under this identification the actual adjacent maps are reduction. -/
theorem coefficientTowerResidue_transition (n : ℕ) (x : N (n+1)) :
    coefficientTowerResidue ℓ n ((coefficientTower ℓ).map (homOfLE (Nat.le_succ n)).op x) =
      ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ (n+1))) _ (coefficientTowerResidue ℓ (n+1) x) := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I := m ^ (n+1+1)) x
  simp only [coefficientTower,Functor.ofOpSequence_map_homOfLE_succ]
  exact (DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow (p := ℓ) (n+1) (n+1+1) (Nat.le_succ _)) a).symm

/-- Multiplication by the precision kills the original finite module. -/
theorem coefficientTower_annihilator (n : ℕ) : ℓ^(n+1) • 𝟙 (N n) = 0 := by
  ext x
  change ℓ^(n+1) • x = 0
  apply (coefficientTowerResidue ℓ n).injective
  rw [map_nsmul,map_zero,nsmul_eq_mul,ZMod.natCast_self,zero_mul]

end DimensionGrowth.EtaleSpecialization
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleNearbyCycles EtaleSpecialization
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {Y : Scheme.{0}} (π : Y ⟶ Spec (.of (_root_.Polynomial k))) [Flat π] [LocallyOfFinitePresentation π]
  (t : Ω) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "XT" => pullback π (trait (k := k) t)
local notation "Z" => pullback π (pencilFieldParameter (k := k) t)
local notation "jT" => pullback.snd (traitGenericParameter (Ω := Ω)).hom (pullback.snd π (trait (k := k) t))

/-- At each regular point, all finite levels of the original ℓ-adic tower
have vanishing cycles in every degree under smooth local acyclicity. -/
theorem geometricTrait_regular_vanishing_adic
    (acyclic : IsUniversallyLocallyAcyclic (π.smoothLocus.ι ≫ π))
    (prime : ringChar Ω = 0 ∨ ℓ.Coprime (ringChar Ω)) (n : ℕ)
    (x : ↥(Z : Scheme.{0})) (hx : x ∈ regularLocus (Z)) (q : ℤ) :
    IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj
      ((vanishing (jT) (traitSpecialMember π t)
        ((constantSheaf (XT).smallEtaleTopology (ModuleCat.{0} ℤ_[ℓ])).obj ((coefficientTower ℓ).obj (op n)))).homology q)) := by
  let e := coefficientTowerResidue ℓ n
  let := Finite.of_equiv _ e.toEquiv.symm
  exact geometricTrait_regular_vanishing_of_cyclic π t _ _ e acyclic
    (prime.imp_right fun h ↦ h.pow_left _) x hx q

end DimensionGrowth.Katz.ProjectivePencil
