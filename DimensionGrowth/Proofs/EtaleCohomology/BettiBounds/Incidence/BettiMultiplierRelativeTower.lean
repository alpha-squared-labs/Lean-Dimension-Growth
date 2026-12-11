/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierPrecisionKernel
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiProjectMultiplierCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LowerShriekHomologyRestrictScalars

/-! Transition maps after integrating the equation multipliers over the
parameter scheme. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EndpointOrthogonality EllipticArtinSchreier Stacks.ArtinSchreier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 1800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "step" n:arg => (homOfLE (Nat.le_succ n)).op

private theorem compactDegree_epi {R : Type} [CommRing R] {X Y : Scheme.{0}} (f : X ⟶ Y)
    (j : CompactificationOf (Over.mk f)) {A B C : EtaleModules.{0,0} R X} (i : A ⟶ B) (p : B ⟶ C)
    (w : i ≫ p = 0) (h : (ShortComplex.mk i p w).ShortExact) (d : ℕ)
    (z : IsZero ((lowerShriekHomology R f j (d+1 : ℕ)).obj A)) :
    Epi ((lowerShriekHomology R f j d).map p) := by
  let E := etaleModuleExtensionByZero.{0,0} R j.immersion
  let D := etaleModuleDirectImage.{0,0} R j.toBase
  let S := ShortComplex.mk i p w
  have h' := h.map_of_exact E
  obtain ⟨δ,_,exactness⟩ := Stacks.Cohomology.RightDerivedDelta.exists_delta_exact_composableArrows₅ h' D
  let t := lowerShriekHomologyIsoRightDerived R f j d
  have z' := z.of_iso ((lowerShriekHomologyIsoRightDerived R f j (d+1)).app A).symm
  have : Epi ((E ⋙ D.rightDerived d).map p) := ((exactness d).exact 1).epi_f (z'.eq_of_tgt _ _)
  have left : Epi (t.inv.app C) := inferInstance
  have both : Epi ((E ⋙ D.rightDerived d).map p ≫ t.inv.app C) := epi_comp' (inferInstanceAs (Epi ((E ⋙ D.rightDerived d).map p))) left
  exact @epi_of_epi_fac _ _ _ _ _ _ _ _ both (t.inv.naturality p).symm

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin L)).obj (cover L (Polynomial L) Polynomial.X))
    (j₀ : CompactificationOf (Over.mk (affineLineStructureMap L))) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Rₙ" n:arg => characterOrderLevel ι ψ n
local notation "χ" n:arg => orderTraceCharacterLevel ι ψ L n

variable (S : CommAlgCat.{0} L) (r : ℕ) (a : Fin r → S) (b : S)
local notation "A" => ↥(multiplierRing S r)
local notation "P" => multiplierLinearPhase r a b
local notation "X" => Spec (CommRingCat.of (A))
local notation "Y" => Spec (CommRingCat.of S)
local notation "π" => multiplierSpec (multiplierGround S r)


include B o j₀ odd nt in
/-- Relative compact cohomology of the order tower is concentrated in
degree twice the number of equations at every finite precision. -/
theorem multiplierOrderRelative_off (j : CompactificationOf (Over.mk (π))) [Nontrivial (A)] (n d : ℕ) (hd : d ≠ 2*r) :
    let U := sheafCompose (X).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
    IsZero (((orderTraceDiagram ι ψ L (P) ⋙ U) ⋙ lowerShriekHomology (O) (π) j d).obj (op n)) := by
  let R := Rₙ n
  let q := Ideal.Quotient.mk ((Ideal.span ({(2:O)} : Set (O)))^n)
  let G := 𝟙_ (EtaleModules.{0,0} R (Y))
  let F := projectMultiplierPhase (χ n) (P)
  let H := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} R (Y)) (d:ℤ)
  let M := (etaleModuleInverseImage.{0,0} R (multiplierConstantMap (F := L) (P))).obj
    (affineLineArtinSchreierSheaf L R (χ n) B o)
  obtain ⟨phase⟩ := multiplierPhaseCharacterIso (χ n) B o (P) (Stacks.ArtinSchreier.etale_ring L (P))
  let u : F ≅ (etaleModuleInverseImage.{0,0} R (π)).obj G ⊗ M :=
    phase ≪≫ (λ_ M).symm ≪≫ ((Functor.Monoidal.εIso (etaleModuleInverseImage.{0,0} R (π))) ⊗ᵢ Iso.refl M)
  obtain ⟨e⟩ := multiplierSystem_fromClosed ι ψ L n B o j₀ odd nt S r a b G
    (isLocallyFreeEtaleModule_tensorUnit R _) j
  let c := (lowerShriekHomologyIsoSingle R (π) j d).app F ≪≫
    (multiplierCompactDegree R (π) j d).mapIso u ≪≫ H.mapIso e
  have z : IsZero ((lowerShriekHomology R (π) j d).obj F) := by
    refine IsZero.of_iso ?_ c
    change IsZero ((DerivedCategory.homologyFunctor _ _).obj ((DerivedCategory.singleFunctor _ _).obj _))
    rcases lt_or_gt_of_ne (show (d : ℤ) ≠ 2 * (r : ℤ) by omega) with h | h
    · exact DerivedCategory.isZero_of_isGE _ _ _ h
    · exact DerivedCategory.isZero_of_isLE _ _ _ h
  exact ((etaleModuleRestrictScalars q (Y)).map_isZero z).of_iso
    ((lowerShriekHomologyRestrictScalarsIso q (π) j d).app F)

include B o j₀ odd nt in
/-- Every prescribed reduction is still epi after the actual top relative
compact direct image. -/
theorem multiplierOrderRelative_top_epi (j : CompactificationOf (Over.mk (π))) [Nontrivial (A)] (n : ℕ) :
    let U := sheafCompose (X).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
    Epi (((orderTraceDiagram ι ψ L (P) ⋙ U) ⋙ lowerShriekHomology (O) (π) j (2*r)).map (step n)) := by
  let U := sheafCompose (X).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
  have : PreservesFiniteLimits U := liftModuleFiniteLimits (O) (X)
  have : PreservesFiniteColimits U := liftModuleFiniteColimits (O) (X)
  have : U.Additive := ⟨by intros; rfl⟩
  obtain ⟨i,w,h⟩ := orderPhaseDiagram_successor_shortExact ι ψ L odd (P) n
  let K := ShortComplex.mk i _ w
  exact compactDegree_epi (π) j (U.map i) _ (K.map U).zero (h.map_of_exact U) (2*r)
    (multiplierOrderRelative_off ι ψ L B o j₀ odd nt S r a b j 1 (2*r+1) (by omega))

end DimensionGrowth.BettiPhaseGraph
