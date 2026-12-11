/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierIterationGeometry

/-! The coordinate and coefficient comparison for the induction step in Katz, Lemma 13. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Polynomial
open Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
set_option synthInstance.maxHeartbeats 1800
set_option maxHeartbeats 140000
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem reindexCompact {X Z Y : Scheme.{0}} (R : Type) [CommRing R]
    {p p' : X ⟶ Y} {q q' : Z ⟶ Y} (hp : p = p') (hq : q' = q)
    (jp : CompactificationOf (Over.mk p)) (jq : CompactificationOf (Over.mk q))
    {M M' : EtaleModules.{0,0} R X} {N' N : EtaleModules.{0,0} R Z}
    (u : M ≅ M') (v : N' ≅ N) (d b : ℤ)
    (step : ∀ (jx : CompactificationOf (Over.mk p')) (jz : CompactificationOf (Over.mk q')),
      Nonempty ((derivedLowerShriek.{0,0} p' jx R).obj ((DerivedCategory.Plus.singleFunctor _ d).obj M') ≅
        (derivedLowerShriek.{0,0} q' jz R).obj ((DerivedCategory.Plus.singleFunctor _ b).obj N'))) :
    Nonempty ((derivedLowerShriek.{0,0} p jp R).obj ((DerivedCategory.Plus.singleFunctor _ d).obj M) ≅
      (derivedLowerShriek.{0,0} q jq R).obj ((DerivedCategory.Plus.singleFunctor _ b).obj N)) := by
  subst p' q'
  obtain ⟨e⟩ := step jp jq
  exact ⟨(derivedLowerShriek.{0,0} p jp R).mapIso ((DerivedCategory.Plus.singleFunctor _ d).mapIso u) ≪≫
    e ≪≫ (derivedLowerShriek.{0,0} q jq R).mapIso ((DerivedCategory.Plus.singleFunctor _ b).mapIso v)⟩

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] (n : ℕ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin L)).obj (cover L (Polynomial L) Polynomial.X))
    (j₀ : CompactificationOf (Over.mk (affineLineStructureMap L)))
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "Rₙ" => characterOrderLevel ι ψ n
local notation "ASₙ" => affineLineArtinSchreierSheaf L (Rₙ) (orderTraceCharacterLevel ι ψ L n) B o
local notation "Mod" A:arg => EtaleModules.{0,0} (Rₙ) (Spec (.of A))
local notation "pb" f:arg => etaleModuleInverseImage.{0,0} (Rₙ) f
local notation "single" d:arg => DerivedCategory.Plus.singleFunctor _ d
local notation "topLine" => multiplierTopFactor ι ψ L n j₀
local notation "weight" p:arg G:arg b:arg => (pb p).obj G ⊗ (pb (multiplierConstantMap (F := L) b)).obj (ASₙ)
local notation "shr" p:arg j:arg => derivedLowerShriek.{0,0} p j (Rₙ)
local notation "spec" => multiplierSpec

include odd nt in
/-- Eliminate the first multiplier in ordinary polynomial coordinates, keeping
all remaining variables and their residual phase. -/
theorem multiplierSystem_first (P S : CommAlgCat.{0} L) (v : P →ₐ[L] S)
    [h : LocallyOfFiniteType (spec v)] (r : ℕ) (a : Fin (r+1) → S) (b : S)
    (G : Mod P) (hG : IsLocallyFreeEtaleModule (Rₙ) G) (d : ℤ)
    (jX : CompactificationOf (Over.mk (spec ((multiplierGround S (r+1)).comp v))))
    (jA : CompactificationOf (Over.mk (spec ((multiplierGround (multiplierSection S (a 0)) r).comp
      ((multiplierSectionMap S (a 0)).comp v))))) :
    let q := multiplierSectionMap S (a 0)
    let w := spec ((multiplierGround (multiplierSection S (a 0)) r).comp (q.comp v))
    Nonempty ((shr (spec ((multiplierGround S (r+1)).comp v)) jX).obj ((single d).obj
      (weight (spec ((multiplierGround S (r+1)).comp v)) G (multiplierLinearPhase (r+1) a b))) ≅
      (shr w jA).obj ((single (d+2)).obj (weight w ((pb (Spec.algebraMap L P)).obj (topLine) ⊗ G)
        (multiplierLinearPhase r (fun i ↦ q (a i.succ)) (q b))))) := by
  let q := multiplierSectionMap S (a 0)
  let U := multiplierSection S (a 0)
  let w := (multiplierGround S r).comp v
  let f := multiplierRingMap q r
  let t : Fin r → S := fun i ↦ a i.succ
  let b' := multiplierLinearPhase r t b
  let w' := (multiplierGround U r).comp (q.comp v)
  let g := spec w
  let pr := Spec.algebraMap (multiplierRing S r) (Polynomial (multiplierRing S r))
  have hg : LocallyOfFiniteType g := by
    change LocallyOfFiniteType (spec ((multiplierGround S r).comp v))
    rw [multiplierSpec_comp]
    exact MorphismProperty.comp_mem _ _ _ (multiplierGroundSpec_finiteType r S) h
  have start : spec ((multiplierGround S (r+1)).comp v) = pr ≫ g :=
    multiplierGround_succ_projection r v
  have sq : spec f ≫ g = spec w' := multiplierSection_square r q v
  let sourceIso := multiplierStepInput (Rₙ) r v a b G (ASₙ)
  let res := multiplierSectionCoefficient (Rₙ) q v r (topLine) G (ASₙ) t b
  apply reindexCompact (Rₙ) start sq jX jA sourceIso res d (d+2)
  intro j₁ j₂
  exact multiplierCompact_eliminate ι ψ L n B o j₀ odd nt (multiplierGround S r (a 0)) b' f
    (multiplierRingMap_surjective q Ideal.Quotient.mk_surjective r)
    (multiplierRingMap_ker q (a 0) (Ideal.mk_ker) r) ((pb g).obj G)
    (isLocallyFreeEtaleModule_inverseImage (Rₙ) g hG) g j₁ j₂ d

end DimensionGrowth.BettiPhaseGraph
