/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierOddDegreeRetract
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactCoefficientTower

/-! Splitting the phase off the covering sheaf at every coefficient precision
where the covering degree is a unit, and after compactly supported cohomology. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.ArtinSchreierTwist

variable {k A Λ : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A]
  [CommRing Λ] (r : A) (et : Algebra.Etale A (Cover k r)) (ψ : AddChar k Λ)

abbrev permutationSheaf (Λ : Type) [CommRing Λ] :=
  (presheafToSheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{0} Λ)).obj
    ((freeSections Λ _).obj (siteObject k r et))

/-- Normalize the projection to the existing image of the weighted deck sum.
Both arrows are defined on the small étale site over the original base. -/
def normalizedCharacterRetract (unit : IsUnit (Fintype.card k : Λ)) :
    Retract (characterSheaf r et ψ) (permutationSheaf r et Λ) := by
  let N := normEnd r et ψ
  let c : Λ := ↑(unit.unit⁻¹)
  have hc : c * (Fintype.card k : Λ) = 1 := by rw [← unit.unit_spec]; exact unit.unit.inv_mul
  have scaled : c • (N ≫ N) = N := by
    rw [show N ≫ N = Fintype.card k • N from normEnd_square r et ψ,
      ← Nat.cast_smul_eq_nsmul Λ, smul_smul, hc, one_smul]
  have split : image.ι N ≫ (c • factorThruImage N) = 𝟙 _ := by
    apply (cancel_epi (factorThruImage N)).mp
    apply (cancel_mono (image.ι N)).mp
    simpa only [Category.assoc, Category.id_comp, Linear.smul_comp, Linear.comp_smul,
      image.fac, image.fac_assoc] using scaled
  exact (⟨image.ι N,c • factorThruImage N,split⟩ : Retract (image N) _).map (presheafToSheaf _ _)

section CoefficientChange
variable {Λ' : Type} [CommRing Λ'] (h : Λ →+* Λ') (χ : AddChar k Λ')
  (compatible : ∀ a, h (ψ a) = χ a)

include compatible in
/-- The normalized deck projector commutes with a coefficient homomorphism,
including the reductions between powers of two. -/
theorem normalizedNorm_coefficientChange (u : IsUnit (Fintype.card k : Λ))
    (v : IsUnit (Fintype.card k : Λ')) :
    ((↑u.unit⁻¹ : Λ) • normEnd r et ψ) ≫ changeFreeSections h (siteObject k r et) =
      changeFreeSections h (siteObject k r et) ≫
        Functor.whiskerRight ((↑v.unit⁻¹ : Λ') • normEnd r et χ) (ModuleCat.restrictScalars h) := by
  have units : Units.map h.toMonoidHom u.unit = v.unit := by
    apply Units.ext
    change h u.unit.val = v.unit.val
    rw [u.unit_spec, v.unit_spec, map_natCast]
  have invs : h (↑u.unit⁻¹) = (↑v.unit⁻¹ : Λ') :=
    congrArg (fun w : Λ'ˣ ↦ (↑w⁻¹ : Λ')) units
  apply NatTrans.ext
  funext X
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let c := (changeFreeSections h (siteObject k r et)).app X
  have eq := ConcreteCategory.congr_hom
    (NatTrans.congr_app (normEnd_coefficientChange h r et ψ χ compatible) X) z
  change c ((↑u.unit⁻¹ : Λ) • ((normEnd r et ψ).app X z)) =
    (↑v.unit⁻¹ : Λ') • ((normEnd r et χ).app X (c z))
  rw [map_smul]
  let V : ModuleCat Λ' := ((freeSections Λ' _).obj (siteObject k r et)).obj X
  let out : _ → V := c
  change h (↑u.unit⁻¹) • out ((normEnd r et ψ).app X z) = _
  rw [invs]
  exact congrArg (fun w : V => (↑v.unit⁻¹ : Λ') • w) eq
end CoefficientChange

variable {S : Scheme.{0}} (j : Spec (.of A) ⟶ S) [IsOpenImmersion j]

/-- The same inclusion and normalized projection split every geometric compact
cohomology group computed with a chosen compactification. -/
def compactCharacterRetract (unit : IsUnit (Fintype.card k : Λ)) (i : ℕ) :
    Retract (AddCommGrpCat.of (compactCohomology j (characterSheaf r et ψ) i))
      (AddCommGrpCat.of (compactCohomology j (permutationSheaf r et Λ) i)) :=
  (normalizedCharacterRetract r et ψ unit).map
    (extensionByZero j Λ ⋙ sheafCompose S.smallEtaleTopology (forget₂ (ModuleCat Λ) AddCommGrpCat.{0}) ⋙
      Sheaf.functorH.{0} S.smallEtaleTopology i)

/-- The splitting exists over the actual group-ring coefficients at every
2-power precision used in the project. -/
theorem level_card_isUnit (n : ℕ) (odd : ringChar k ≠ 2) :
    IsUnit (Fintype.card k : FiniteCoefficients.Level k n) := by
  have h : IsUnit (Fintype.card k : ZMod (2 ^ n)) := (ZMod.isUnit_iff_coprime ..).mpr
    ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two odd))).pow_right n)
  simpa only [map_natCast] using h.map (algebraMap (ZMod (2 ^ n)) (FiniteCoefficients.Level k n))

def compactLevelCharacterRetract (n i : ℕ) (θ : AddChar k (FiniteCoefficients.Level k n)) (odd : ringChar k ≠ 2) :
    Retract (AddCommGrpCat.of (compactCohomology j (characterSheaf r et θ) i))
      (AddCommGrpCat.of (compactCohomology j (permutationSheaf r et (FiniteCoefficients.Level k n)) i)) :=
  compactCharacterRetract r et θ j (level_card_isUnit n odd) i

end DimensionGrowth.ArtinSchreierTwist
