/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalPhaseLineSquare
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedCellExcision
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactNilpotentInvariance

/-! On a weight-invertible ambient chart, the full zero mask is the image
of the actual integral inverse-coordinate cell, also on nonclosed points. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)

section Equations
variable {R : Type} [CommRing R] {m : ℕ} (J : Ideal (Poly R m)) (d : Poly R m)

/-- The polynomial-coordinate morphism of the inverse graph is an
immersion with precisely the principal locally closed image. -/
theorem principalEquationPolynomial_immersion : IsImmersion (sp (principalEquationPolynomial J d)) := by
  let O := (inverseCoordinateOpenIso (Ideal.Quotient.mk J d))
  let h := Spec.algebraMap (Poly R m ⧸ J) (principalEquationRing J d)
  have eq : h = O.inv ≫ Scheme.Opens.ι (X:=Spec (.of (Poly R m ⧸ J))) (PrimeSpectrum.basicOpen (Ideal.Quotient.mk J d)) := by
    rw [← inverseCoordinateOpenIso_over (Ideal.Quotient.mk J d),Iso.inv_hom_id_assoc]
  have : IsOpenImmersion h := eq ▸ inferInstance
  have : IsClosedImmersion (sp (Ideal.Quotient.mk J)) := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom _) Ideal.Quotient.mk_surjective
  have comp : h ≫ sp (Ideal.Quotient.mk J) = sp (principalEquationPolynomial J d) := by
    rw [show h = Spec.map (CommRingCat.ofHom (algebraMap _ (principalEquationRing J d))) from rfl,←Spec.map_comp]
    rfl
  rw [←comp]
  infer_instance

theorem principalEquationPolynomial_range : Set.range (sp (principalEquationPolynomial J d)) =
    {x | J ≤ x.asIdeal ∧ d ∉ x.asIdeal} := by
  let q := Ideal.Quotient.mk J
  change Set.range (PrimeSpectrum.comap q ∘ PrimeSpectrum.comap (algebraMap _ (principalEquationRing J d))) = _
  rw [Set.range_comp,PrimeSpectrum.localization_away_comap_range _ (q d)]
  change PrimeSpectrum.comap q '' (PrimeSpectrum.comap q ⁻¹' (PrimeSpectrum.basicOpen d : Set _)) = _
  rw [Set.image_preimage_eq_inter_range,range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker]
  ext x
  exact and_comm
end Equations

section Cell
variable {b m : ℕ} (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val)) (j : Fin m)
local notation "J" => integralSignedCellIdeal s m a
local notation "den" => integralSignedCellDenominator s m a j
local notation "inc" => sp (principalEquationPolynomial (J) (den))
local notation "row" i:arg => integralPatternTest s m i
local notation "big" => Spec (.of (Poly (IntegralPatternRing m b s) m))

/-- The raw cell specifies the complete mask at every scheme point. -/
theorem integralSignedCell_coordinateRange (x : (big)) : x ∈ Set.range (inc) ↔
    (2 : Poly (IntegralPatternRing m b s) m) ∉ x.asIdeal ∧ X j ∉ x.asIdeal ∧
      ∀ i : Fin s.1.val, i ∈ a ↔ row i ∈ x.asIdeal := by
  classical
  rw [principalEquationPolynomial_range]
  change Ideal.span (Set.range (fun i : a ↦ row i.val)) ≤ x.asIdeal ∧
    2 * X j * (∏ i ∈ aᶜ,row i) ∉ x.asIdeal ↔ _
  rw [Ideal.span_le,x.isPrime.mul_mem_iff_mem_or_mem,x.isPrime.mul_mem_iff_mem_or_mem,x.isPrime.prod_mem_iff]
  constructor
  · rintro ⟨pos,neg⟩
    refine ⟨fun e ↦ neg (Or.inl (Or.inl e)),fun e ↦ neg (Or.inl (Or.inr e)),fun i ↦ ⟨fun hi ↦
      pos (Set.mem_range_self (⟨i,hi⟩ : a)),fun hi ↦ ?_⟩⟩
    by_contra off
    exact neg (Or.inr ⟨i,Finset.mem_compl.mpr off,hi⟩)
  · rintro ⟨two,weight,mask⟩
    refine ⟨?_,?_⟩
    · rintro _ ⟨i,rfl⟩
      exact (mask i).mp i.property
    · rintro ((h|h)|⟨i,off,hit⟩)
      · exact two h
      · exact weight h
      · exact Finset.mem_compl.mp off ((mask i).mpr hit)

variable {Y A : Scheme.{0}} (c : Y ⟶ Spec (.of (Poly (IntegralPatternRing m b s) m))) (t : A ⟶ Spec (.of (integralSignedCellRing s m a j))) (v : A ⟶ Y)
  (sq : IsPullback t v (Spec.map (CommRingCat.ofHom (principalEquationPolynomial (integralSignedCellIdeal s m a)
    (integralSignedCellDenominator s m a j)))) c)
  (units : ∀ z : Y, (2 : Poly (IntegralPatternRing m b s) m) ∉ (c z).asIdeal ∧ X j ∉ (c z).asIdeal)

include sq units in
/-- Any base change to the ambient graph with two and its weight coordinate
inverted presents the full zero mask, including its original scheme structure. -/
theorem integralSignedCell_pullbackMask : IsImmersion v ∧ Set.range v =
    {z | ∀ i : Fin s.1.val, i ∈ a ↔ row i ∈ (c z).asIdeal} := by
  have := principalEquationPolynomial_immersion (J) (den)
  refine ⟨MorphismProperty.of_isPullback (P:=@IsImmersion) sq inferInstance,?_⟩
  apply Set.ext
  intro y
  change (∃ x, v x = y) ↔ _
  constructor
  · rintro ⟨x,hx⟩
    have step : (c y) ∈ Set.range (inc) := ⟨t x,(congrArg (fun f : A ⟶ big ↦ f x) sq.w).trans (congrArg c hx)⟩
    exact ((integralSignedCell_coordinateRange s a j _).mp step).2.2
  · intro mask
    obtain ⟨q,eq⟩ := (integralSignedCell_coordinateRange s a j _).mpr ⟨(units y).1,(units y).2,mask⟩
    obtain ⟨x,_,hx⟩ := Scheme.exists_preimage_of_isPullback sq q y eq
    exact ⟨x,hx⟩
end Cell

/-- Reduced immersed leaves with the raw cell's range are finite universal
homeomorphisms onto that raw cell over the same ambient scheme. -/
theorem reducedSignedLeaf_finiteHomeomorphism {Y A V : Scheme.{0}} (v : A ⟶ Y) [IsImmersion v]
    (u : V ⟶ Y) [IsImmersion u] [IsReduced V] (same : Set.range u = Set.range v) :
    ∃ e : V ⟶ A, e ≫ v = u ∧ IsFinite e ∧ UniversalHomeomorphism e := by
  obtain ⟨e,fac⟩ := reduced_factorsThroughImmersion v u same.le
  have : IsImmersion (e ≫ v) := fac ▸ inferInstance
  have : IsImmersion e := IsImmersion.of_comp e v
  have sur : Function.Surjective e := by
    intro a
    obtain ⟨x,hx⟩ := same.ge (Set.mem_range_self a)
    exact ⟨x,v.isEmbedding.injective ((congrArg (fun f : V ⟶ Y ↦ f x) fac).trans hx)⟩
  have : IsClosedImmersion e := IsClosedImmersion.of_isPreimmersion e (Set.range_eq_univ.mpr sur ▸ isClosed_univ)
  exact ⟨e,fac,inferInstance,(universalHomeomorphism_iff_integral_universallyInjective_surjective e).mpr
    ⟨inferInstance,inferInstance,⟨sur⟩⟩⟩

end DimensionGrowth.Fourier
