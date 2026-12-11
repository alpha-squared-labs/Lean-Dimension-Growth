/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.Properties.CohenMacaulay
public import StacksFrontier.RingTheory.CohenMacaulay.FlatLocalHom
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension

/-! Ground-field change for Katz, Lemma 9 (pp. 883–884). Over an algebraic
closure the projection is integral and faithfully flat. Stacks 00R5 gives
Cohen–Macaulay ascent in this case and 0ECG gives the dimension comparison. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem localCM_iff (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
    IsCohenMacaulayLocalRingPropForm R ↔ Module.IsMaximalCohenMacaulay R R := by
  have ne : IsLocalRing.maximalIdeal R • (⊤ : Submodule R R) ≠ ⊤ := by
    simpa using (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have dep : localRingDepth R = Module.depth R (IsLocalRing.maximalIdeal R) R := by
    simp only [localRingDepth, Module.depth, ite_eq_right ne, iSup_subtype, Set.mem_ofPred_eq]
  change ((localRingDepth R : WithBot ℕ∞) = ringKrullDim R) ↔ _
  rw [dep]
  rfl

/-- Flat integral extensions of Noetherian rings preserve Cohen–Macaulayness. -/
private theorem cm_ring_of_integral_flat {R S : Type*} [CommRing R] [CommRing S]
    [IsNoetherianRing R] [IsNoetherianRing S] [Algebra R S] [Algebra.IsIntegral R S] [Module.Flat R S]
    (cm : IsCohenMacaulayRing R) : IsCohenMacaulayRing S := by
  intro q hq
  let p := q.comap (algebraMap R S)
  have : p.IsPrime := hq.comap _
  have : q.LiesOver p := ⟨rfl⟩
  let _ := Localization.AtPrime.algebraOfLiesOver p q
  have mono : StrictMono (PrimeSpectrum.comap (algebraMap R S)) :=
    fun _ _ h ↦ Ideal.IsIntegral.under_lt_under h
  have ht := Order.height_le_height_apply_of_strictMono _ mono (⟨q,hq⟩ : PrimeSpectrum S)
  rw [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at ht
  have hd : ringKrullDim (Localization.AtPrime q) ≤ ringKrullDim (Localization.AtPrime p) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q),
      IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)]
    exact_mod_cast ht
  exact (localCM_iff _).mpr
    (Module.isMaximalCohenMacaulay_self_and_ringKrullDim_eq_of_flat
      ((localCM_iff _).mp (cm p)) (Or.inr hd)).1

/-- Pulling back a Cohen–Macaulay scheme along a flat integral morphism
preserves the condition when the source is locally Noetherian. -/
theorem isCohenMacaulay_of_flat_integral {Y X : Scheme.{0}} [IsLocallyNoetherian Y]
    (a : Y ⟶ X) [IsIntegralHom a] [Flat a] (cm : AlgebraicGeometry.IsCohenMacaulay X) :
    AlgebraicGeometry.IsCohenMacaulay Y := by
  rw [AlgebraicGeometry.isCohenMacaulay_iff] at cm ⊢
  intro y
  obtain ⟨U, hy, hR, hcm⟩ := cm (a y)
  let V := a ⁻¹ᵁ U.val
  have aff : IsAffineOpen V := U.property.preimage a
  let ρ := (a.app U.val).hom
  let := ρ.toAlgebra
  have : IsNoetherianRing Γ(Y,V) := IsLocallyNoetherian.component_noetherian ⟨V,aff⟩
  have : Algebra.IsIntegral Γ(X,U.val) Γ(Y,V) := ⟨a.isIntegral_app U.val U.property⟩
  have flat := a.flat_appLE U.property aff (le_rfl : V ≤ a ⁻¹ᵁ U.val)
  rw [Scheme.Hom.appLE_eq_app] at flat
  have : Module.Flat Γ(X,U.val) Γ(Y,V) := flat
  exact ⟨⟨V,aff⟩,hy,inferInstance,cm_ring_of_integral_flat hcm⟩

private theorem dim_range_closedEmbedding {V X : Scheme.{0}} (i : V ⟶ X) [IsClosedImmersion i]
    (Z : Set X) (h : Set.range i = Z) : topologicalKrullDim V = topologicalKrullDim Z :=
  i.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq.trans
    (congrArg (fun U : Set X ↦ topologicalKrullDim U) h)

/-- A surjective integral morphism preserves the dimension of a closed subset
when one takes its full inverse image. -/
theorem dim_preimage_closed_of_integral_surjective {Y X : Scheme.{0}} (a : Y ⟶ X) [IsIntegralHom a] [Surjective a]
    (Z : Set X) (hZ : IsClosed Z) : topologicalKrullDim (a ⁻¹' Z : Set Y) = topologicalKrullDim Z := by
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨Z,hZ⟩ : Closeds X)
  have image : Set.range I.subschemeι = Z :=
    I.range_subschemeι.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal _)
  let j := pullback.fst a I.subschemeι
  have : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (pullback.fst a I.subschemeι))
  have image' : Set.range j = a ⁻¹' Z := (Scheme.Pullback.range_fst a I.subschemeι).trans (congrArg _ image)
  exact (dim_range_closedEmbedding j _ image').symm.trans
    ((topologicalKrullDim_eq_of_isIntegralHom_of_surjective (pullback.snd a I.subschemeι)).trans
      (dim_range_closedEmbedding _ Z image))

private theorem component_image_of_flat_integral {Y X : Scheme.{0}} (a : Y ⟶ X)
    [IsIntegralHom a] [Flat a] (C : Set Y) (hC : C ∈ irreducibleComponents Y) :
    a '' C ∈ irreducibleComponents X := by
  let η := hC.1.genericPoint
  have cc := isClosed_of_mem_irreducibleComponents _ hC
  have ge : IsGenericPoint η C := hC.1.isGenericPoint_genericPoint cc
  have hcl := a.isClosedMap C cc
  refine ⟨hC.1.image _ a.continuous.continuousOn, fun T hT inc ↦ ?_⟩
  obtain ⟨ζ, hζ⟩ := QuasiSober.sober hT.closure isClosed_closure
  obtain ⟨w, hwη, hw⟩ := Flat.generalizingMap a (hζ.specializes (subset_closure (inc ⟨η, ge.mem, rfl⟩)))
  have hCw : C ⊆ closure ({w} : Set Y) := ge.def ▸ hwη.closure_subset
  have hwC := hC.2 isIrreducible_singleton.closure hCw (subset_closure (Set.mem_singleton w))
  have hz : ζ ∈ a '' C := ⟨w, hwC, hw⟩
  exact subset_closure.trans (hζ.def ▸ closure_minimal (Set.singleton_subset_iff.mpr hz) hcl)

/-- Equidimensionality ascends under a flat, surjective integral morphism. -/
theorem component_dim_of_flat_integral_surjective {Y X : Scheme.{0}} (a : Y ⟶ X)
    [IsIntegralHom a] [Surjective a] [Flat a]
    (eqdim : ∀ C ∈ irreducibleComponents X, topologicalKrullDim C = topologicalKrullDim X)
    (C : Set Y) (hc : C ∈ irreducibleComponents Y) : topologicalKrullDim C = topologicalKrullDim Y := by
  apply le_antisymm (topologicalKrullDim_subspace_le Y C)
  rw [topologicalKrullDim_eq_of_isIntegralHom_of_surjective a,
    ← eqdim _ (component_image_of_flat_integral a C hc)]
  have : QuasiSober (a '' C : Set X) := (a.isClosedMap C (isClosed_of_mem_irreducibleComponents _ hc)).isClosedEmbedding_subtypeVal.quasiSober
  let p : C → (a '' C : Set X) := fun x ↦ ⟨a x.val, x.val, x.property, rfl⟩
  have cl : IsClosedMap p := (a.isClosedMap.domRestrict (isClosed_of_mem_irreducibleComponents _ hc)).subtype_mk _
  apply Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap p
    ((a.continuous.comp continuous_subtypeVal).subtype_mk _)
    _ (Or.inl cl.specializingMap)
  rintro ⟨_,y,hy,rfl⟩
  exact ⟨⟨y,hy⟩,rfl⟩
end DimensionGrowth.Katz
