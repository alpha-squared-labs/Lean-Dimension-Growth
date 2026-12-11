/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneDeckFieldExtension
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedCoverScalarExtension

/-! Equivariant scalar extension on the rational cohomology of the actual two-root charts. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 125000

private theorem paste_square {C : Type*} [Category* C] {A B D : C} {x : A ⟶ A}
    {y : B ⟶ B} {z : D ⟶ D} {u : A ⟶ B} {v : B ⟶ D}
    (h : x ≫ u = u ≫ y) (h' : y ≫ v = v ≫ z) : x ≫ (u ≫ v) = (u ≫ v) ≫ z := by
  rw [reassoc_of% h,h',Category.assoc]

private theorem functor_square {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A B : C} {x : A ⟶ A} {y : B ⟶ B} {u : A ⟶ B} (h : x ≫ u = u ≫ y) :
    F.map x ≫ F.map u = F.map u ≫ F.map y := by
  rw [← F.map_comp,h,F.map_comp]

private theorem functor_square_power {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A B : C} (x : A ⟶ A) (n : ℕ) {y : B ⟶ B} {u : A ⟶ B}
    (h : (End.of x ^ n).asHom ≫ u = u ≫ y) :
    (End.of (F.map x) ^ n).asHom ≫ F.map u = F.map u ≫ F.map y := by
  rw [← map_end_pow F x n]
  exact functor_square F h

private theorem tower_power_square {I C : Type*} [Category* I] [Category* C]
    {A B : I ⥤ C} (x : A ⟶ A) (n : ℕ) {y : B ⟶ B} {c : A ⟶ B}
    (h : ∀ i, (End.of (x.app i) ^ n).asHom ≫ c.app i = c.app i ≫ y.app i) :
    (End.of x ^ n).asHom ≫ c = c ≫ y := by
  apply NatTrans.ext
  funext i
  exact (congrArg (· ≫ c.app i) (map_end_pow ((evaluation I C).obj i) x n)).trans (h i)

section Chart
open scoped TensorProduct
open EllipticHalving
variable {k F E R S : Type} [Field k] [Fintype k] [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] [CommRing R] [Algebra F R] [CommRing S] [Algebra E S]
    [Algebra k R] [Algebra k S] (e : E ⊗[F] R ≃ₐ[E] S) (r s : R) (u v : S)
    (hr : baseChartRingMap e r = u) (hs : baseChartRingMap e s = v)
    (scalars : ∀ t : k, baseChartRingMap e (algebraMap k R t) = algebraMap k S t)
    [LocallyOfFiniteType (Spec.algebraMap E S)]
    (J : CompactificationOf (Over.mk (Spec.algebraMap F R)))
    (J' : CompactificationOf (Over.mk (Spec.algebraMap E S)))
    (Ω : Type) [Field Ω] [Algebra F Ω] [Algebra E Ω] [IsScalarTower F E Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (i : ℤ)
    (p a : ℕ) [Fact p.Prime] [CharP F p] [CharP E p] (q : Fintype.card F = p^a)
    (m : ℕ) (q' : Fintype.card E = p^(a*(m+1)))
local notation "Λ" => ℤ_[ℓ]
local notation "T" => EtaleSpecialization.coefficientTower ℓ ⋙ ModuleCat.uliftFunctor.{1,0} (Λ)
local notation "π" => Spec.algebraMap R (deckPairRing k r s)
local notation "π'" => Spec.algebraMap S (deckPairRing k u v)
local notation "D" => locallyConstantCoefficient (Λ) (Spec (.of (deckPairRing k r s))) ⋙
  etaleModuleDirectImage.{0,0} (Λ) (π)
local notation "D'" => locallyConstantCoefficient (Λ) (Spec (.of (deckPairRing k u v))) ⋙
  etaleModuleDirectImage.{0,0} (Λ) (π')
local notation "g" => Spec.map (CommRingCat.ofHom (baseChartRingMap e))
local notation "f" => Spec.algebraMap F R
local notation "f'" => Spec.algebraMap E S
local notation "H" => compactSupportSheafCohomology (Λ) (f) J Ω i
local notation "H'" j:arg => compactSupportSheafCohomology (Λ) (f') j Ω i
local notation "Fr" => arithmeticDeckTowerFrobenius (k := k) r s J Ω ℓ i p a q
local notation "Fr'" j:arg => arithmeticDeckTowerFrobenius (k := k) u v j Ω ℓ i p (a*(m+1)) q'
local notation "Lin" => rationalLim.{1} (ℓ := ℓ)
local notation "deck" t:arg => (arithmeticDeckTowerAction r s J Ω ℓ i t).asHom
local notation "deck'" j:arg t:arg => (arithmeticDeckTowerAction u v j Ω ℓ i t).asHom

local notation "Fr₀" => compactSupportSheafFrobenius (Λ) (f) J Ω p a q i
local notation "Fr₁" j:arg => compactSupportSheafFrobenius (Λ) (f') j Ω p (a*(m+1)) q' i

omit [LocallyOfFiniteType (f')] in
include scalars hr hs in
/-- Compare all coefficient modules on the scalar-extended two-root chart.
Both identities hold on the same isomorphism, naturally in the coefficients. -/
theorem arithmeticDeckCoefficientFieldExtension :
    ∃ (K : CompactificationOf (Over.mk (f'))) (c : (D) ⋙ (H) ≅ (D') ⋙ (H' K)),
      (∀ (M : ModuleCat.{1} (Λ)) (t : PhaseDeck k),
        (H).map (arithmeticDeckSheafAction r s (Λ) M t).asHom ≫ c.hom.app M =
        c.hom.app M ≫ (H' K).map (arithmeticDeckSheafAction u v (Λ) M t).asHom) ∧
      (∀ M, (End.of ((Fr₀).app ((D).obj M)) ^ (m+1)).asHom ≫ c.hom.app M =
        c.hom.app M ≫ (Fr₁ K).app ((D').obj M)) := by
  have fin : IsFinite (π) := (IsFinite.SpecMap_iff _).mpr
    (RingHom.finite_algebraMap.mpr (deckPairRing_finite k r s))
  obtain ⟨K,b,bFr⟩ := compactSheafFieldExtension_of_pullback (Λ) (f) J E Ω i p a q m q' (g) (f')
    (AffineEtaleStalk.etaleChartBasePullback e)
  let bc := coverFunctionsBaseChange (Λ) (π) (π') (g) _
    (deckChartExtension_pullback (k := k) e r s u v hr hs)
  let c : (D) ⋙ (H) ≅ (D') ⋙ (H' K) :=
    Functor.isoWhiskerLeft (D) b ≪≫ Functor.isoWhiskerRight bc (H' K)
  refine ⟨K,c,?_,?_⟩
  · intro M t
    let d := (arithmeticDeckSheafAction r s (Λ) M t).asHom
    let d' := (arithmeticDeckSheafAction u v (Λ) M t).asHom
    have hc : (etaleModuleInverseImage.{0,0} (Λ) (g)).map d ≫ (bc.app M).hom =
        (bc.app M).hom ≫ d' :=
      (deckChartExtension_permutation e r s u v hr hs scalars (Λ) M t).symm
    exact paste_square (b.hom.naturality d) (functor_square (H' K) hc)
  · intro M
    exact paste_square (bFr ((D).obj M)) ((Fr₁ K).naturality (bc.app M).hom).symm

include scalars hr hs in
/-- The field comparison uses the coefficient reductions and all deck maps
on the original arithmetic towers, for any two compactifications. -/
theorem arithmeticDeckTowerFieldExtension :
    ∃ c : ((T) ⋙ (D) ⋙ (H)) ≅ ((T) ⋙ (D') ⋙ (H' J')),
      (∀ t : PhaseDeck k, (deck t) ≫ c.hom = c.hom ≫ (deck' J' t)) ∧
      (End.of (Fr) ^ (m+1)).asHom ≫ c.hom = c.hom ≫ (Fr' J') := by
  obtain ⟨K,b,bd,bf⟩ := arithmeticDeckCoefficientFieldExtension e r s u v hr hs scalars J Ω ℓ i p a q m q'
  let tc := Functor.isoWhiskerLeft (T) b
  let cc := deckCompactificationTowerIso (k := k) u v K J' Ω ℓ i
  refine ⟨tc ≪≫ cc,?_,?_⟩
  · intro t
    have h : (deck t) ≫ tc.hom = tc.hom ≫ (deck' K t) := by
      apply NatTrans.ext
      funext n
      exact bd ((T).obj n) t
    exact paste_square h (deckCompactificationTowerIso_deck u v K J' Ω ℓ i t)
  · have h : (End.of (Fr) ^ (m+1)).asHom ≫ tc.hom = tc.hom ≫ (Fr' K) :=
      tower_power_square (Fr) (m+1) (fun n ↦ bf ((T).obj n))
    exact paste_square h (deckCompactificationTowerIso_frobenius (k := k) u v K J' Ω ℓ i p (a*(m+1)) q')

include scalars hr hs in
/-- The actual rational cohomologies on two scalar-extended polynomial charts
with arbitrary compactifications admit one isomorphism intertwining every
deck translation and the residue-degree power of Frobenius. -/
theorem arithmeticDeckFieldExtension :
    ∃ c : (Lin).obj ((T) ⋙ (D) ⋙ (H)) ≅ (Lin).obj ((T) ⋙ (D') ⋙ (H' J')),
      (∀ t : PhaseDeck k, (arithmeticDeckRationalAction r s J Ω ℓ i t).asHom ≫ c.hom =
        c.hom ≫ (arithmeticDeckRationalAction u v J' Ω ℓ i t).asHom) ∧
      (End.of ((Lin).map (Fr)) ^ (m+1)).asHom ≫ c.hom = c.hom ≫ (Lin).map (Fr' J') := by
  obtain ⟨c,dc,fc⟩ := arithmeticDeckTowerFieldExtension e r s u v hr hs scalars J J' Ω ℓ i p a q m q'
  refine ⟨(Lin).mapIso c,fun t ↦ functor_square (Lin) (dc t),?_⟩
  exact functor_square_power (Lin) (Fr) (m+1) (u := c.hom) (y := (Fr' J')) fc

end Chart
end DimensionGrowth.Deligne
