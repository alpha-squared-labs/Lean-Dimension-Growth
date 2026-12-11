/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtBinarySpecialization
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagramComparison

/-! Specialization of any integral tower compared precision by precision
with the actual regular finite-coefficient sheaves on one affine phase. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An embedding of the uncut mod-two group into a set of size less than
the residue characteristic controls any tower with the same integral-module
groups at each precision. No naturality of the comparison in the tower
index or exactness of a cut functor is needed. -/
theorem fourierRegularTower_specialize_of_modTwoEmbedding {k A : Type} [Field k] [Fintype k]
    [CommRing A] [Nontrivial A] [Algebra k A] (r : A) {X : Scheme.{0}}
    (j : Spec (.of A) ⟶ X) [IsOpenImmersion j] (d : ℕ)
    (tower : ℕᵒᵖ ⥤ ModuleCat.{0} (Integral k))
    (compare : ∀ n : ℕ, Nonempty (tower.obj ⟨n⟩ ≅ (fourierCompactModuleFunctor j (Integral k) d).obj
      ((fourierIntegralLevelDiagram (k := k) r).obj ⟨n⟩)))
    {Q : Type} [Finite Q]
    (emb : moduleCohomology (fourierRegularIntegralSheaf (k := k) r j 1) d ↪ Q)
    (large : Nat.card Q < ringChar k) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit tower)) := by
  let H := fourierModuleCohomologyFunctor X (Integral k) d
  let F n := fourierRegularIntegralSheaf (k := k) r j n
  have : Finite (moduleCohomology (F 1) d) := Finite.of_injective emb emb.injective
  have small := (Nat.card_le_card_of_injective emb emb.injective).trans_lt large
  obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp nt
  let u := universal k ℤ_[2] a
  let p := ringChar k
  have hp : p.Prime := CharP.char_is_prime k p
  have order : u^p = 1 := by
    rw [show u = universal k ℤ_[2] a from rfl,← (universal k ℤ_[2]).map_nsmul_eq_pow,nsmul_eq_mul,
      CharP.cast_eq_zero k p,zero_mul,(universal k ℤ_[2]).map_zero_eq_one]
  have moved : specialize k ι ψ u ≠ 1 := by
    rw [show u = universal k ℤ_[2] a from rfl,specialize_universal]
    intro eq
    exact ha (by simpa only [twoAdicLift_apply,map_one] using congrArg ι eq)
  have cop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm odd)
  have inv : IsUnit (p : ℤ_[2]) := PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr cop)
  have unit : IsUnit (p : Integral k) := by simpa only [map_natCast] using inv.map (algebraMap ℤ_[2] (Integral k))
  have fixed := fourierRegularIntegralSheaf_fixed_of_binary r j d hp u order unit small
  apply extendScalars_zero_of_fixedScalar _ _ moved
  intro x
  apply Concrete.limit_ext tower
  intro n
  rw [(limit.π tower n).hom.map_smul]
  let c := n.unop
  let iso : tower.obj n ≅ H.obj (F c) := (compare c).some ≪≫ H.mapIso (fourierCompactRestrictionIso j (modPow k c) _)
  apply iso.toLinearEquiv.injective
  exact (iso.hom.hom.map_smul u _).trans (fixed c _)

end DimensionGrowth
