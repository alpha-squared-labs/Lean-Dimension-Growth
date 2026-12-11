/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityBinaryTateGeneration
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedResidualCover
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitChartCompactLine

/-! A global constant Tate coordinate as an additive sheaf. For residue
coefficients it is linear. An actual root of the original residual phase
trivializes its character on the whole affine parameter. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)] {S : Scheme.{0}}
    (g : S ⟶ Spec (.of K)) [LocallyOfFiniteType g]
local notation "T" => standardLineProjectiveCompactification K
local notation "q" => pullback.snd (T).p g
local notation "P" => pullback (T).p g
local notation "C" Z:arg N:arg => (constantSheaf (Scheme.smallEtaleTopology Z) _).obj N

/-- The global top sheaf for constant finite module coefficients on a
projective parameter line, after forgetting the coefficient action. -/
@[no_expose] def projectiveTateConstant_underlyingOfBinary {Λ : Type} [CommRing Λ]
    (base : binaryHigherBound (q) 2 1) (N : ModuleCat.{0} Λ) [Finite N] (n : ℕ)
    (ann : ∀ x : N, (2^n) • x = 0) :
    underlyingAbelian (((push (q) Λ).rightDerived 2).obj (C (P) N)) ≅
    underlyingAbelian (C S N) := by
  let A := (forget₂ (ModuleCat.{0} Λ) Ab).obj N
  let u := projectiveTate_parameterMap K g A (2^n) (by simp [NeZero.ne (2 : K)]) ann
  have : IsIso u := projectiveTate_isIsoOfBinaryBound K g base A n ann
  exact moduleHigherUnderlyingIso (q) (C (P) N) 2 ≪≫
    ((abelianEtalePush (q)).rightDerived 2).mapIso (constantUnderlyingAbelian (X := (P)) N) ≪≫
    (asIso u).symm ≪≫ (constantUnderlyingAbelian (X := S) N).symm

/-- An additive sheaf isomorphism between residue modules uniquely lifts
to a residue-linear one. -/
@[no_expose] def residueModuleSheafIsoOfAdditive (m : ℕ) {Y : Scheme.{0}}
    {F G : Sheaf Y.smallEtaleTopology (ModuleCat.{0} (ZMod m))}
    (e : underlyingAbelian F ≅ underlyingAbelian G) : F ≅ G := by
  let f := forget₂ (ModuleCat.{0} (ZMod m)) Ab
  letI : f.Full := by
    constructor
    intro X Y v
    let h : X →+ Y := v.hom
    exact ⟨ModuleCat.ofHom (h.toZModLinearMap m),by ext; rfl⟩
  exact (sheafCompose Y.smallEtaleTopology f).preimageIso e

variable {k A Λ : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A] [Nontrivial A]
    [CommRing Λ] (r : A) (et : Algebra.Etale A (Cover k r)) (ψ : AddChar k Λ)
local notation "B" => Spec (.of A)
local notation "M" => ModuleCat.{0} Λ
local notation "V" => siteObject k r et
local notation "G" => characterSheaf r et ψ

/-- A root in the original parameter algebra splits the original character
on the parameter itself, with its full module action. -/
@[no_expose] def residualCharacter_rootConstant (x : A) (root : x ^ Fintype.card k - x = r) :
    G ≅ C (B) (ModuleCat.of Λ Λ) := by
  let z := (pointsEquiv k r (RingHom.id A)).symm ⟨x,root⟩
  let s : B ⟶ (V).left := Spec.map (CommRingCat.ofHom z.val)
  have w : s ≫ (V).hom = 𝟙 (B) := by
    change Spec.map (CommRingCat.ofHom z.val) ≫ Spec.map (CommRingCat.ofHom (AdjoinRoot.of (equation k r))) = _
    rw [← Spec.map_comp,← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext z.property)
  exact ((identityPullbackIso Λ (B)).app (G)).symm ≪≫
    eqToIso (congrArg (fun f ↦ (arithmeticPullback f M).obj (G)) w.symm) ≪≫
    (arithmeticPullbackComp M s (V).hom).app (G) ≪≫
    (arithmeticPullback s M).mapIso (residualCover_pullbackConstant r et ψ) ≪≫
    arithmeticPullbackConstant M s _

end DimensionGrowth.EndpointOrthogonality
