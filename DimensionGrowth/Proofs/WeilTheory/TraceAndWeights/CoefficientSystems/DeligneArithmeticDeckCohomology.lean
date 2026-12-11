/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneAffineDeckAction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleEmbedding.LocallyConstantPushforward
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportExt
import Mathlib.CategoryTheory.Endomorphism

/-! The arithmetic deck group acts on the sheaf of functions on the
finite cover and hence on one compact cohomology group in each degree.
Coefficient endomorphisms commute with its canonical geometric Frobenius. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open DeckPair
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {R : Type} [CommRing R] [Algebra k R] (r s : R)
local notation "A" => deckPairRing k r s
local notation "x" => additive k r s
local notation "y" => square k r s

def arithmeticSign : Multiplicative (Fin 2) →* R where
  toFun b := if finTwoEquiv b.toAdd then -1 else 1
  map_one' := rfl
  map_mul' a b := by
    change (if finTwoEquiv (a.toAdd + b.toAdd) then _ else _) = _
    generalize a.toAdd = c
    generalize b.toAdd = d
    fin_cases c <;> fin_cases d <;> norm_num [finTwoEquiv]

local notation "inc" => algebraMap R (A)
local notation "δ" t:arg => algebraMap k R (t : PhaseDeck k).1.toAdd
local notation "ε" t:arg => arithmeticSign (R := R) (t : PhaseDeck k).2

def arithmeticDeckOperator (t : PhaseDeck k) : A →ₐ[R] A :=
  changeCoordinates k r s r s (-(δ t)) (ε t) (by
    have eq := (FiniteField.frobeniusAlgHom k R).commutes (-t.1.toAdd)
    change algebraMap k R (-t.1.toAdd) ^ Fintype.card k = _ at eq
    rw [map_neg] at eq
    rw [eq,sub_self,add_zero]) (by
    change s = (if finTwoEquiv t.2.toAdd then (-1 : R) else 1)^2*s
    split <;> simp)

local notation "d" t:arg => arithmeticDeckOperator r s t
theorem arithmeticDeckOperator_additive (t : PhaseDeck k) : (d t) (x) = (x) - (inc) (δ t) := by
  simp [arithmeticDeckOperator,sub_eq_add_neg]
theorem arithmeticDeckOperator_square (t : PhaseDeck k) : (d t) (y) = (inc) (ε t) * (y) := by
  simp [arithmeticDeckOperator]

def arithmeticDeckAction : PhaseDeck k →* (A →ₐ[R] A) where
  toFun := arithmeticDeckOperator r s
  map_one' := by
    apply DeckPair.hom_ext
    · rw [arithmeticDeckOperator_additive]
      change (x) - (inc) (algebraMap k R 0) = x
      simp
    · rw [arithmeticDeckOperator_square]
      change (inc) (arithmeticSign (R := R) 1) * (y) = y
      simp
  map_mul' t u := by
    apply DeckPair.hom_ext
    · change _ = (d t) ((d u) (x))
      rw [arithmeticDeckOperator_additive,arithmeticDeckOperator_additive,map_sub,
        arithmeticDeckOperator_additive,AlgHom.commutes]
      change (x) - (inc) (algebraMap k R (t.1.toAdd+u.1.toAdd)) = _
      rw [map_add,map_add]
      abel
    · change _ = (d t) ((d u) (y))
      rw [arithmeticDeckOperator_square,arithmeticDeckOperator_square,map_mul,
        arithmeticDeckOperator_square,AlgHom.commutes]
      change (inc) (arithmeticSign (R := R) (t.2*u.2)) * (y) = _
      rw [map_mul,map_mul]
      ring

local notation "π" => Spec.algebraMap R (A)
local notation "a" t:arg => Spec.map (CommRingCat.ofHom ((arithmeticDeckAction r s) t).toRingHom)

theorem arithmeticDeck_over (t : PhaseDeck k) : (a t) ≫ (π) = (π) := by
  unfold Spec.algebraMap
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (((arithmeticDeckAction r s) t).commutes)))

section ScalarExtension
variable {E : Type} [Field E] [Algebra k E] [Algebra E R] [IsScalarTower k E R]
  [Algebra E (Alg k)] [IsScalarTower k E (Alg k)]
local notation "Ω₀" => Alg k
local notation "V₀" => geometricRing (k := k) (E := E) Ω₀ r s
local notation "insertR" => (Algebra.TensorProduct.includeRight : A →ₐ[E] V₀)
local notation "insertΩ" => algebraMap Ω₀ V₀

/-- Base change of the arithmetic action on the direct-image cover is
exactly the inverse translation in the twist–Frobenius comparison. -/
theorem arithmeticDeckAction_baseChange (t : PhaseDeck k) :
    Algebra.TensorProduct.map (AlgHom.id Ω₀ Ω₀) ((arithmeticDeckAction r s t).restrictScalars E) =
      affineDeckAction (E := E) r s t := by
  let opDeck := arithmeticDeckAction r s t
  let action := Algebra.TensorProduct.map (AlgHom.id Ω₀ Ω₀) (opDeck.restrictScalars E)
  have right (b : A) : action ((insertR) b) = (insertR) (opDeck b) := by
    change (1 : Ω₀) ⊗ₜ[E] opDeck b = _
    rfl
  have scalar (z : k) : (insertR) ((inc) (algebraMap k R z)) = (insertΩ) (algebraMap k Ω₀ z) := by
    rw [IsScalarTower.algebraMap_apply k E R,← IsScalarTower.algebraMap_apply E R (A),
      AlgHom.commutes,IsScalarTower.algebraMap_apply k E Ω₀,← IsScalarTower.algebraMap_apply E Ω₀ V₀]
  apply geometric_ext
  · intro z
    change action ((insertR) ((inc) z)) = inverseDeckTranslation (E := E) _ r s (chart (k := k) (E := E) Ω₀ r s z)
    rw [right,opDeck.commutes]
    simp only [inverseDeckTranslation,translate_chart]
    rfl
  · change action ((insertR) (x)) = inverseDeckTranslation (E := E) _ r s (DeckPair.x (k := k) (E := E) Ω₀ r s)
    rw [right,show opDeck (x) = _ from arithmeticDeckOperator_additive r s t,map_sub,scalar]
    simp only [inverseDeckTranslation,translate_x,sub_eq_add_neg,map_neg]
    rfl
  · change action ((insertR) (y)) = inverseDeckTranslation (E := E) _ r s (DeckPair.y (k := k) (E := E) Ω₀ r s)
    rw [right,show opDeck (y) = _ from arithmeticDeckOperator_square r s t,map_mul]
    simp only [inverseDeckTranslation,translate_y]
    congr 1
    change (insertR) ((inc) (if finTwoEquiv t.2.toAdd then -1 else 1)) =
      (insertΩ) (if finTwoEquiv t.2.toAdd then -1 else 1)
    split <;> simp only [map_neg,map_one]
end ScalarExtension

variable (Λ : Type) [CommRing Λ] (M : Type 1) [AddCommGroup M] [Module Λ M]
local notation "V" => Spec (.of (A))
local notation "W" => Spec (.of R)
local notation "F" => (etaleModuleDirectImage.{0,0} Λ (π)).obj (smallEtaleLocallyConstantMapsModuleSheaf.{0,0} Λ (V) M)
local notation "pull" t:arg => locallyConstantPushforwardMap.{0,0} Λ M (π) (π) (a t) (arithmeticDeck_over r s t)

/-- Precomposition with the inverse translations on the arithmetic cover,
viewed on the finite direct image of the constant coefficient. -/
def arithmeticDeckSheafAction : PhaseDeck k →* End (F) where
  toFun t := .of (pull t)
  map_one' := by
    have idA : (a (1 : PhaseDeck k)) = 𝟙 _ := by
      rw [map_one]
      exact Spec.map_id _
    apply End.ext
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    rw [locallyConstantPushforwardMap_hom_app]
    have eq : pullback.map U.unop.hom (π) U.unop.hom (π) (𝟙 _) (a (1 : PhaseDeck k)) (𝟙 _)
        (by simp) (by rw [idA]; simp) = 𝟙 _ := by
      apply pullback.hom_ext <;> simp only [pullback.map_fst,pullback.map_snd,Category.comp_id,Category.id_comp,idA]
    rw [eq]
    rfl
  map_mul' t u := by
    apply End.ext
    change _ = (pull u) ≫ (pull t)
    rw [locallyConstantPushforwardMap_comp]
    have eq : (a t) ≫ (a u) = (a (t*u)) := by
      rw [map_mul,← Spec.map_comp]
      apply congrArg Spec.map
      exact CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
    have transport {f h : V ⟶ V} (hf : f ≫ (π) = (π)) (hh : h ≫ (π) = (π)) (e : f = h) :
        locallyConstantPushforwardMap.{0,0} Λ M (π) (π) f hf = locallyConstantPushforwardMap.{0,0} Λ M (π) (π) h hh := by
      cases e
      rfl
    exact transport _ _ eq.symm

variable {E : Type} [Field E] [Fintype E] [Algebra E R] (j : CompactificationOf (Over.mk (Spec.algebraMap E R)))
    (Ω : Type) [Field Ω] [Algebra E Ω] (i : ℤ)
local notation "single" => Stacks.DerivedIndexing.singlePlusFunctor (EtaleModules.{0,0} Λ (W)) 0
local notation "compact" => compactSupportFrobeniusFunctor.{0,0} Λ (Spec.algebraMap E R) j Ω
local notation "Hi" => DerivedCategory.Plus.homologyFunctor (ModuleCat.{1} Λ) i
local notation "H" => (single) ⋙ (compact) ⋙ (Hi)

/-- The action on the actual common geometric compact cohomology module. -/
def arithmeticDeckCompactAction : PhaseDeck k →* End ((H).obj (F)) :=
  ((H).mapEnd (F)).comp (arithmeticDeckSheafAction r s Λ M)

theorem arithmeticDeckCompactAction_commutes (p e : ℕ) [Fact p.Prime] [CharP E p]
    (card : Fintype.card E = p^e) (t : PhaseDeck k) :
    let φ := (Hi).map (canonicalCompactSupportFrobenius.{0,0} Λ (Spec.algebraMap E R) j Ω p e card ((single).obj (F)))
    (arithmeticDeckCompactAction r s Λ M j Ω i t).asHom ≫ φ = φ ≫ (arithmeticDeckCompactAction r s Λ M j Ω i t).asHom := by
  let u := (single).map ((arithmeticDeckSheafAction r s Λ M) t).asHom
  let θ := canonicalCompactSupportFrobeniusNatTrans.{0,0} Λ (Spec.algebraMap E R) j Ω p e card
  exact (Hi).map_comp _ _ |>.symm.trans ((congrArg (Hi).map (θ.naturality u)).trans ((Hi).map_comp _ _))

end DimensionGrowth.Deligne
