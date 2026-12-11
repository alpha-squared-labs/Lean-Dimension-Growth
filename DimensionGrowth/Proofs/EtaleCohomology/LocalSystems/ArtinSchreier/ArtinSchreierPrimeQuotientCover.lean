/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierEtaleSheaf
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierFiniteCharacterSwan

/-! The quotient of the represented additive cover by a trace hyperplane
over its entire base, compatibly with the original translations. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Finset Module
open scoped Classical
namespace DimensionGrowth.ArtinSchreierTwist

variable (k : Type) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
  [Algebra (ZMod p) k] {A : Type} [CommRing A] [Nontrivial A] [Algebra k A] (r : A) (h : k)
set_option quotPrecheck false

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "s" => algebraMap k A h * r
local notation "E" => Cover k r
local notation "q" => Fintype.card k
local notation "n" => finrank (ZMod p) k
local notation "c" => algebraMap k E
local notation "z" => generator k r
local notation "w" => ∑ i ∈ range n, ((c h)*z)^(p^i)

private theorem sum_pth_sub {B : Type} [CommRing B] [CharP B p] (l : ℕ) (u : B) :
    (∑ i ∈ range l, u^(p^i))^p - (∑ i ∈ range l, u^(p^i)) = u^(p^l) - u := by
  induction l with
  | zero => simp [(Fact.out : p.Prime).ne_zero]
  | succ l ih =>
    rw [sum_range_succ,add_pow_char,← pow_mul,pow_succ]
    linear_combination ih

local instance quotientCover_nontrivial : Nontrivial E := by
  let b := (finiteEtale_fibre k A r).2.some
  exact b.repr.toEquiv.nontrivial
local instance quotientCover_primeChar : CharP E p := charP_of_injective_algebraMap (c).injective p

private theorem traceCoordinate_equation :
    (w)^p-(w) = algebraMap A E s := by
  have card : p^n = q := by simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K := ZMod p) (V := k)).symm
  rw [sum_pth_sub,card,mul_pow,← map_pow,FiniteField.pow_card,← mul_sub,generator_equation,map_mul]
  rfl

/-- The morphism of affine algebras for the trace quotient over the
original base. -/
def primeQuotientPoint : PointsOver (ZMod p) s (algebraMap A E) :=
  (pointsEquiv (ZMod p) s _).symm ⟨w,by rw [ZMod.card]; exact traceCoordinate_equation k p r h⟩

@[simp] theorem primeQuotientPoint_generator :
    (primeQuotientPoint k p r h).val (generator (ZMod p) s) = w :=
  congrArg Subtype.val ((pointsEquiv (ZMod p) s _).apply_symm_apply _)

variable [Algebra (ZMod p) A]
local notation "t" a:arg => Algebra.trace (ZMod p) k (h*a)

/-- Translating upstairs changes the quotient coordinate by the prime-field
trace. This equality is on the two represented coordinate rings. -/
theorem primeQuotientPoint_deck (a : k) :
    (deck k r a).val.comp (primeQuotientPoint k p r h).val =
      (primeQuotientPoint k p r h).val.comp (deck (ZMod p) s (t a)).val := by
  let f := (primeQuotientPoint k p r h).val
  have over (x : A) : f (AdjoinRoot.of _ x) = algebraMap A E x :=
    DFunLike.congr_fun (primeQuotientPoint k p r h).property x
  have const (x : k) : (deck k r a).val (c x) = c x :=
    DFunLike.congr_fun (deck k r a).property (algebraMap k A x)
  apply AdjoinRoot.ringHom_ext
  · ext x
    change (deck k r a).val (f (AdjoinRoot.of _ x)) = f ((deck (ZMod p) s (t a)).val (AdjoinRoot.of _ x))
    have eq : (deck (ZMod p) s (t a)).val (AdjoinRoot.of _ x) = AdjoinRoot.of _ x :=
      DFunLike.congr_fun (deck (ZMod p) s (t a)).property x
    rw [eq,over]
    exact DFunLike.congr_fun (deck k r a).property x
  · change (deck k r a).val ((primeQuotientPoint k p r h).val (generator (ZMod p) s)) =
      f ((deck (ZMod p) s (t a)).val (generator (ZMod p) s))
    rw [primeQuotientPoint_generator,deck_generator,map_add,
      show f (generator (ZMod p) s) = w from primeQuotientPoint_generator ..]
    have tr := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) k (h*a)
    rw [Nat.card_zmod] at tr
    have mapped := congrArg (c) tr
    simp only [map_sum,map_pow,map_mul] at mapped
    have target : f (algebraMap (ZMod p) (Cover (ZMod p) s) (t a)) = c (algebraMap (ZMod p) k (t a)) := by
      exact (over _).trans (DFunLike.congr_fun (RingHom.ext_zmod
        ((algebraMap A E).comp (algebraMap (ZMod p) A)) ((c).comp (algebraMap (ZMod p) k))) (t a))
    rw [target,mapped,map_sum]
    simp only [map_pow,map_mul,const,deck_generator,mul_add,add_pow_char_pow,sum_add_distrib]

/-- The additive map describing the deck action of the prime quotient. -/
def traceDeckHom : k →+ ZMod p :=
  (Algebra.trace (ZMod p) k).toAddMonoidHom.comp (AddMonoidHom.mulLeft h)

omit [CharP k p] in
theorem traceDeckHom_surjective (nh : h ≠ 0) : Function.Surjective (traceDeckHom k p h) := by
  intro u
  obtain ⟨v,hv⟩ := Algebra.trace_surjective (ZMod p) k u
  refine ⟨v/h,?_⟩
  change Algebra.trace (ZMod p) k (h*(v/h)) = _
  rwa [show h * (v / h) = v by field_simp]

omit [CharP k p] in
theorem traceDeckHom_kernel_index (nh : h ≠ 0) : (traceDeckHom k p h).ker.index = p := by
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr (traceDeckHom_surjective k p h nh)]
  simp

private theorem primeCharacter_faithful {C : Type} [Field C] (θ : AddChar (ZMod p) C)
    (nt : θ ≠ 1) (x : ZMod p) : θ x = 1 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_,fun h ↦ h ▸ θ.map_zero_eq_one⟩
  by_contra nz
  apply nt
  ext y
  have repr : (y/x).val • x = y := by rw [nsmul_eq_mul,ZMod.natCast_zmod_val,div_mul_cancel₀ _ nz]
  change θ y = 1
  rw [← repr,θ.map_nsmul_eq_pow,hx,one_pow]

omit [CharP k p] in
/-- The trace hyperplane is exactly the kernel of the prescribed nontrivial
character, over its given coefficient field, and has additive index p. -/
theorem exists_primeQuotient_character {C : Type} [Field C] (χ : AddChar k C) (nt : χ ≠ 1) :
    ∃ (h : k) (θ : AddChar (ZMod p) C), h ≠ 0 ∧ θ ≠ 1 ∧
      (traceDeckHom k p h).ker.index = p ∧
      (∀ a : k, χ a = θ (traceDeckHom k p h a)) ∧
      (∀ a : k, χ a = 1 ↔ a ∈ (traceDeckHom k p h).ker) := by
  obtain ⟨θ,h,nθ,nh,hphase⟩ := ArtinSchreierInfinity.finiteField_trace_factor (p := p) χ nt
  exact ⟨h,θ,nh,nθ,traceDeckHom_kernel_index k p h nh,hphase,fun a ↦ (hphase a ▸ primeCharacter_faithful p θ nθ _)⟩

local notation "eqEt" => (finiteEtale_fibre k A r).1
local notation "ep" => (finiteEtale_fibre (ZMod p) A s).1

/-- The trace map between the actual objects of the small étale site. -/
def sitePrimeQuotient : siteObject k r eqEt ⟶ siteObject (ZMod p) s ep :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (primeQuotientPoint k p r h).val)) (by
    change Spec.map (CommRingCat.ofHom (primeQuotientPoint k p r h).val) ≫
      Spec.map (CommRingCat.ofHom (AdjoinRoot.of (equation (ZMod p) s))) =
      Spec.map (CommRingCat.ofHom (algebraMap A E))
    rw [← Spec.map_comp]
    exact congrArg (fun u : A →+* E ↦ Spec.map (CommRingCat.ofHom u)) (primeQuotientPoint k p r h).property)

theorem sitePrimeQuotient_deck (a : k) :
    siteDeck k r eqEt a ≫ sitePrimeQuotient k p r h =
      sitePrimeQuotient k p r h ≫ siteDeck (ZMod p) s ep (t a) := by
  apply MorphismProperty.Over.Hom.ext
  change Spec.map (CommRingCat.ofHom (deck k r a).val) ≫ Spec.map (CommRingCat.ofHom (primeQuotientPoint k p r h).val) =
    Spec.map (CommRingCat.ofHom (primeQuotientPoint k p r h).val) ≫ Spec.map (CommRingCat.ofHom (deck (ZMod p) s (t a)).val)
  simp only [← Spec.map_comp]
  exact congrArg (fun u ↦ Spec.map (CommRingCat.ofHom u)) (primeQuotientPoint_deck k p r h a)

end DimensionGrowth.ArtinSchreierTwist
