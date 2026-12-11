/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFieldCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFieldRanks
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionPhaseCharts
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionIncidenceCoordinates

/-! Finite-coefficient groups of a single closed hyperplane, with both
models of the ambient coefficient sheaf evaluated on the same chart. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology MvPolynomial
open AlgebraicGeometry.SmallEtale
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier WeilDeformation
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Λ" n:arg => ZMod (2^(n+1))
local notation "pb" R:arg g:arg => etaleModuleInverseImage.{0,0} R g
local notation "sg" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)
local notation "B" => parameterSite

attribute [local instance] sectionRestrictionPush sectionRestrictionSheaf
  restrictionPolyIntegrallyClosed sectionRestrictionPolyNoeth restrictionMarkedIntegrallyClosed sectionRestrictionMarkedNoeth

/-- All precisions and all complementary degrees on the same finite section. -/
@[expose] def SectionModelSurjections {Ω : Type} [Field Ω] {X Z : Scheme.{0}} (i : Z ⟶ X) (u : X ⟶ Spec (.of Ω))
    (J : CompactificationOf (Over.mk u)) (JZ : CompactificationOf (Over.mk (i ≫ u))) (d : ℕ)
    (F : ∀ n : ℕ, EtaleModules.{0,0} (Λ n) X) : Prop :=
  ∀ r ≤ d, ∀ n : ℕ, ∃ t :
    (compactlySupportedCohomologyGroup.{0,0} Ω (i ≫ u) JZ (Λ n) ((2*d-r:ℕ):ℤ)).obj
      ((sg).obj ((pb (Λ n) i).obj (F n))) ⟶
    (compactlySupportedCohomologyGroup.{0,0} Ω u J (Λ n) ((2*(d+1)-r:ℕ):ℤ)).obj
      ((sg).obj (F n)), Function.Surjective t

theorem SectionModelSurjections.of_iso {Ω : Type} [Field Ω] {X Z : Scheme.{0}} {i : Z ⟶ X} {u : X ⟶ Spec (.of Ω)}
    {J : CompactificationOf (Over.mk u)} {JZ : CompactificationOf (Over.mk (i ≫ u))} {d : ℕ}
    {F G : ∀ n : ℕ, EtaleModules.{0,0} (Λ n) X} (h : SectionModelSurjections i u J JZ d F) (e : ∀ n, F n ≅ G n) :
    SectionModelSurjections i u J JZ d G := by
  intro r le n
  obtain ⟨t,sur⟩ := h r le n
  let a := (compactlySupportedCohomologyGroup.{0,0} Ω u J (Λ n) ((2*(d+1)-r:ℕ):ℤ)).mapIso ((sg).mapIso (e n))
  let b := (compactlySupportedCohomologyGroup.{0,0} Ω (i ≫ u) JZ (Λ n) ((2*d-r:ℕ):ℤ)).mapIso
    ((sg).mapIso ((pb (Λ n) i).mapIso (e n)))
  exact ⟨b.inv ≫ t ≫ a.hom,a.toLinearEquiv.surjective.comp (sur.comp b.toLinearEquiv.symm.surjective)⟩

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L Ω : Type) [Field L] [Fintype L] [Algebra k L] [Field Ω] [Algebra L Ω]

/-- Pullback of the finite arithmetic coefficient level to the polynomial chart. -/
abbrev additiveModelLevel {m : ℕ} (P : Poly L m) (n : ℕ) :=
  (pb (Λ n) (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ:=Fin m) (algebraMap L Ω))))).obj
    (LAdicSheaf.etaleLevel (B) ((B).obj (Spec (.of (Poly L m))) (schemeSizeBelow_spec_mvPolynomial L (B) (Fin m))) 2
      (orderPhaseAdicSheaf (L:=L) ι ψ P (parameterBasepoint L (MvPolynomial.eval (fun _ : Fin m ↦ (0:L)))) (B) _) n)

/-- Pullback of the finite arithmetic signed coefficient level to the
principal open of the original marked coordinate. -/
abbrev signedModelLevel {m : ℕ} (v : Fin m) (P : Poly L m) (x : GeometricPoint (Spec (.of (signedCoordinateRing L v))))
    (odd : ringChar L ≠ 2) (n : ℕ) :=
  (pb (Λ n) (Spec.map (CommRingCat.ofHom (signedCoordinateChange L Ω v).toRingHom))).obj
    (LAdicSheaf.etaleLevel (B) ((B).obj (Spec (.of (signedCoordinateRing L v))) (signedCoordinate_small v (B))) 2
      (signedOrderAdicSheaf (L:=L) ι ψ (algebraMap (Poly L m) (signedCoordinateRing L v) P)
        (algebraMap (Poly L m) (signedCoordinateRing L v) (X v)) (IsLocalization.Away.algebraMap_isUnit _)
        (signedCoordinate_two v odd) x (B) _) n)

end DimensionGrowth.BettiPhaseGraph
