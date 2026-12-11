/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneAdicDeckCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportTowerExcision

/-! On the closed stratum of the square parameter the quadratic involution
fixes every geometric sheet after arbitrary base change, even on a nilpotent
thickening. It acts trivially on coefficient functions and compact cohomology. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open DeckPair
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
variable (k : Type) [Field k]
def quadraticDeckElement : PhaseDeck k := (1, Multiplicative.ofAdd 1)

variable {k} [Fintype k] {R : Type} [CommRing R] [Algebra k R] (r s : R)
local notation "A" => deckPairRing k r s
local notation "V" => Spec (.of (A))
local notation "π" => Spec.algebraMap R (A)
local notation "g" => quadraticDeckElement k
local notation "d" => arithmeticDeckAction r s (g)
local notation "σ" => Spec.map (CommRingCat.ofHom (d).toRingHom)

theorem nilpotentDeck_fieldPoint (nil : IsNilpotent s) {K : Type} [Field K] (b : Spec (.of K) ⟶ (V)) :
    b ≫ (σ) = b := by
  let u := (Spec.preimage b).hom
  let : Algebra R K := (u.comp (algebraMap R (A))).toAlgebra
  let v : (A) →ₐ[R] K := { __ := u, commutes' := fun _ ↦ rfl }
  have sy : v (square k r s) = 0 := by
    have h : (v (square k r s))^2 = algebraMap R K s := by rw [← map_pow,square_eq,AlgHom.commutes]
    have zero := isNilpotent_iff_eq_zero.mp (nil.map (algebraMap R K))
    exact eq_zero_of_pow_eq_zero (h.trans zero)
  have eq : v.comp (d) = v := by
    apply DeckPair.hom_ext
    · change v ((d) (additive k r s)) = _
      rw [show (d) (additive k r s) = _ from arithmeticDeckOperator_additive r s (g)]
      change v (additive k r s - algebraMap R (A) (algebraMap k R 0)) = _
      simp
    · change v ((d) (square k r s)) = _
      rw [show (d) (square k r s) = _ from arithmeticDeckOperator_square r s (g),map_mul,sy,mul_zero]
  rw [← Spec.map_preimage b,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ (DFunLike.congr_fun eq x)))

theorem nilpotentDeck_sheafAction (nil : IsNilpotent s) (Λ : Type) [CommRing Λ] (M : Type 1) [AddCommGroup M] [Module Λ M] :
    arithmeticDeckSheafAction r s Λ M (g) = 1 := by
  apply End.ext
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  change (locallyConstantPushforwardMap.{0,0} Λ M (π) (π) (σ) (arithmeticDeck_over r s (g))).hom.app U = _
  rw [locallyConstantPushforwardMap_hom_app]
  let Z := pullback U.unop.hom (π)
  let first := pullback.fst U.unop.hom (π)
  let second := pullback.snd U.unop.hom (π)
  let a := pullback.map U.unop.hom (π) U.unop.hom (π) (𝟙 _) (σ) (𝟙 _)
    (by simp) (by rw [arithmeticDeck_over];simp)
  have fixed (x : Z) : a x = x := by
    let h := Z.fromSpecResidueField x
    have eq : h ≫ a = h := by
      apply pullback.hom_ext
      · simp [a,Category.assoc]
      · simpa only [a,Category.assoc,pullback.map_snd] using (nilpotentDeck_fieldPoint (k := k) r s nil (h ≫ second))
    let z := (default : Spec (Z.residueField x))
    have e := congrArg (fun m : Spec (Z.residueField x) ⟶ Z ↦ m z) eq
    change a (h z) = h z at e
    simpa only [h,Scheme.fromSpecResidueField_apply] using e
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro h
  exact LocallyConstant.ext fun x ↦ congrArg h (fixed x)

variable {E : Type} [Field E] [Algebra E R] (j : CompactificationOf (Over.mk (Spec.algebraMap E R)))
    (Ω : Type) [Field Ω] [Algebra E Ω] (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ)

local notation "Λ₀" => ℤ_[ℓ]
local notation "T₀" => EtaleSpecialization.coefficientTower ℓ ⋙ ModuleCat.uliftFunctor.{1,0} (Λ₀)
local notation "D₀" => locallyConstantCoefficient (Λ₀) (V) ⋙ etaleModuleDirectImage.{0,0} (Λ₀) (π)
local notation "H₀" => compactSupportSheafCohomology (Λ₀) (Spec.algebraMap E R) j Ω i
local notation "U₀" => (T₀) ⋙ (D₀) ⋙ (H₀)
local notation "Q₀" => ModuleCat.extendScalars.{0,0,1} (algebraMap (Λ₀) ℚ_[ℓ])
local notation "V₀" => (Q₀).obj (limit (U₀))

theorem nilpotentDeck_rationalAction (nil : IsNilpotent s) :
    arithmeticDeckRationalAction r s j Ω ℓ i (g) = 1 := by
  have each : arithmeticDeckTowerAction r s j Ω ℓ i (g) = 1 := by
    apply End.ext
    apply NatTrans.ext
    funext n
    change (arithmeticDeckCompactAction r s ℤ_[ℓ] _ j Ω i (g)).asHom = _
    unfold arithmeticDeckCompactAction
    rw [MonoidHom.comp_apply,nilpotentDeck_sheafAction r s nil,map_one]
    rfl
  let α := (Q₀).mapEnd (limit (U₀))
  exact (congrArg (fun t ↦ α ((lim.mapEnd (U₀)) t)) each).trans (by rw [map_one,map_one])

variable (ι : ℚ_[ℓ] →+* ℂ)
local notation "β" => ModuleCat.extendScalars.{0,0,1} ι

def complexDeckRepresentation : Representation ℂ (PhaseDeck k) ((β).obj (V₀)) :=
  (ModuleCat.endRingEquiv ((β).obj (V₀))).toMonoidHom.comp
    (((β).mapEnd (V₀)).comp (arithmeticDeckRationalAction r s j Ω ℓ i))

/-- The complete signed character subspace on the nilpotent stratum
vanishes in every degree, for every additive character. -/
theorem nilpotentDeck_signedSpace (nil : IsNilpotent s) (ψ : AddChar k ℂ) :
    (characterTwist (complexDeckRepresentation r s j Ω ℓ i ι) (arithmeticDeckCharacter ψ)).invariants = ⊥ := by
  let ρ := complexDeckRepresentation (k := k) r s j Ω ℓ i ι
  have idρ : ρ (g) = 1 := by
    change (ModuleCat.endRingEquiv ((β).obj (V₀))) (((β).mapEnd (V₀)) (arithmeticDeckRationalAction r s j Ω ℓ i (g))) = _
    rw [nilpotentDeck_rationalAction r s j Ω ℓ i nil,map_one]
    rfl
  have sign : arithmeticDeckCharacter ψ (g) = -1 := by
    rw [arithmeticDeckCharacter_apply]
    change (-1 : ℂ) * ψ 0 = -1
    simp
  apply le_antisymm _ bot_le
  intro x invariant
  have fixed : arithmeticDeckCharacter ψ (g) • ρ (g) x = x := invariant (g)
  rw [sign,idρ] at fixed
  have annih : ((-1 : ℂ)-1) • x = 0 := by simpa only [sub_smul,one_smul,one_apply_eq_self,sub_eq_zero] using fixed
  exact (smul_eq_zero.mp annih).resolve_left (by norm_num)

end DimensionGrowth.Deligne
