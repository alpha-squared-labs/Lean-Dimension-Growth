/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierPhasePullback
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierKummerLine
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierBaseCoefficient

/-! Katz, Lemma 13, using the project's own weighted Artin–Schreier
sheaves on both affine schemes, with the optional quadratic sign. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier Stacks.ArtinSchreier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 1600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Phase
variable {L R : Type} [Field L] [Fintype L] [CommRing R] {A : Type} [CommRing A] [Algebra L A]

/-- The original sheafified image of weighted translations, in the
universe used for the derived compact direct image. -/
def projectMultiplierPhase (χ : AddChar L R) (b : A) : EtaleModules.{0,0} R (Spec (.of A)) :=
  (sheafCompose (Spec (.of A)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} R)).obj
    (ArtinSchreierTwist.characterSheaf b (Stacks.ArtinSchreier.etale_ring L b) χ)

end Phase

/-- Apply the indicated degree of the absolute compact direct image to a
sheaf concentrated in degree zero. -/
def multiplierCompactDegree (R : Type) [CommRing R] {X Y : Scheme.{0}} (f : X ⟶ Y)
    (j : CompactificationOf (Over.mk f)) (q : ℤ) : EtaleModules.{0,0} R X ⥤ EtaleModules.{0,0} R Y :=
  DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} R X) (0 : ℤ) ⋙
    derivedLowerShriek.{0,0} f j R ⋙ DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} R Y) q

/-- Comparison between two compact images of affine phases, with a common
coefficient pulled back from the parameter scheme. -/
def ProjectPhaseComparison {L R T A Z : Type} [Field L] [Fintype L] [CommRing R]
    [CommRing T] [CommRing A] [CommRing Z] [Algebra L A] [Algebra L Z]
    {Y : Scheme.{0}} (χ : AddChar L R) (p : Spec (.of A) ⟶ Spec (.of T))
    (i : Spec (.of Z) ⟶ Spec (.of T)) (g : Spec (.of T) ⟶ Y)
    (jx : CompactificationOf (Over.mk (p ≫ g))) (jz : CompactificationOf (Over.mk (i ≫ g)))
    (x : A) (z : Z) (qx qz : ℤ) (G : EtaleModules.{0,0} R (Spec (.of T))) : Prop :=
  Nonempty ((multiplierCompactDegree R (p ≫ g) jx qx).obj
    ((etaleModuleInverseImage.{0,0} R p).obj G ⊗ projectMultiplierPhase χ x) ≅
    (multiplierCompactDegree R (i ≫ g) jz qz).obj
    ((etaleModuleInverseImage.{0,0} R i).obj G ⊗ projectMultiplierPhase χ z))

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] (n : ℕ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin L)).obj (cover L (Polynomial L) Polynomial.X))
    (j₀ : CompactificationOf (Over.mk (affineLineStructureMap L))) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "χ" => orderTraceCharacterLevel ι ψ L n
local notation "Rₙ" => characterOrderLevel ι ψ n
local notation "phaseComparison" Ω:arg S:arg v:arg r:arg a:arg b:arg q:arg jx:arg jz:arg G:arg =>
  ProjectPhaseComparison (A := ↥(multiplierRing S r)) (Z := ↥(multiplierZeroRing r S a)) (T := ↥S) (χ)
    (multiplierSpec (multiplierGround S r)) (multiplierSpec (multiplierZeroMap r S a))
    (multiplierSpec (V := CommAlgCat.of L Ω) v) jx jz (multiplierLinearPhase r a b) (multiplierZeroMap r S a b)
    (q + 2*r) q G

include B o j₀ odd nt in
/-- Multiplier elimination over an algebraically closed extension, with
any locally free base coefficient at the given precision. -/
theorem projectMultiplierComparison_of_locallyFree (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra L Ω]
    (S : CommAlgCat.{0} L) (v : Ω →ₐ[L] S) [LocallyOfFiniteType (multiplierSpec (V := CommAlgCat.of L Ω) v)]
    (r : ℕ) (a : Fin r → S) (b : S) (q : ℤ)
    (jx : CompactificationOf (Over.mk (multiplierSpec (multiplierGround S r) ≫ multiplierSpec (V := .of L Ω) v)))
    (jz : CompactificationOf (Over.mk (multiplierSpec (multiplierZeroMap r S a) ≫ multiplierSpec (V := .of L Ω) v)))
    (G : EtaleModules.{0,0} (Rₙ) (Spec (.of S))) (free : IsLocallyFreeEtaleModule (Rₙ) G) :
    phaseComparison Ω S v r a b q jx jz G := by
  let g := multiplierSpec (V := CommAlgCat.of L Ω) v
  let π := multiplierSpec (multiplierGround S r)
  let i := multiplierSpec (multiplierZeroMap r S a)
  let x := multiplierLinearPhase r a b
  let z := multiplierZeroMap r S a b
  obtain ⟨ex⟩ := multiplierPhaseCharacterIso (χ) B o x (Stacks.ArtinSchreier.etale_ring L x)
  obtain ⟨ez⟩ := multiplierPhaseCharacterIso (χ) B o z (Stacks.ArtinSchreier.etale_ring L z)
  obtain ⟨h⟩ := multiplierSystem_geometricBaseCoefficient ι ψ L n B o j₀ odd nt Ω S v r a b G free q jx jz
  exact ⟨(multiplierCompactDegree (Rₙ) (π ≫ g) jx (q + 2*r)).mapIso (Iso.refl _ ⊗ᵢ ex) ≪≫ h ≪≫
    (multiplierCompactDegree (Rₙ) (i ≫ g) jz q).mapIso (Iso.refl _ ⊗ᵢ ez.symm)⟩

include B o j₀ odd nt in
/-- The two base coefficients needed on the unit chart, at every dyadic
level, including the zero quotient. -/
theorem projectMultiplierComparison_additive_and_sign (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra L Ω]
    (S : CommAlgCat.{0} L) [Nontrivial S] (v : Ω →ₐ[L] S) [LocallyOfFiniteType (multiplierSpec (V := CommAlgCat.of L Ω) v)]
    (r : ℕ) (a : Fin r → S) (b : S) (q : ℤ)
    (jx : CompactificationOf (Over.mk (multiplierSpec (multiplierGround S r) ≫ multiplierSpec (V := .of L Ω) v)))
    (jz : CompactificationOf (Over.mk (multiplierSpec (multiplierZeroMap r S a) ≫ multiplierSpec (V := .of L Ω) v)))
    (u : S) (hu : IsUnit u) (et : Algebra.Etale S (KummerSign.Cover u)) :
    phaseComparison Ω S v r a b q jx jz (𝟙_ (EtaleModules.{0,0} (Rₙ) (Spec (.of S)))) ∧
    phaseComparison Ω S v r a b q jx jz
      ((sheafCompose (Spec (.of S)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Rₙ))).obj
        (KummerSign.signSheaf u et (Rₙ))) := by
  let : Algebra Ω S := v.toRingHom.toAlgebra
  have twoK : IsUnit (2 : k) := isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)
  have two : IsUnit (2 : Ω) := by simpa only [map_ofNat] using (twoK.map (algebraMap k L)).map (algebraMap L Ω)
  constructor
  · exact projectMultiplierComparison_of_locallyFree ι ψ L n B o j₀ odd nt Ω S v r a b q jx jz _
      (isLocallyFreeEtaleModule_tensorUnit (Rₙ) _)
  · exact projectMultiplierComparison_of_locallyFree ι ψ L n B o j₀ odd nt Ω S v r a b q jx jz _
      (liftedKummerSign_locallyFree (Rₙ) Ω two u hu et)

end DimensionGrowth.BettiPhaseGraph
