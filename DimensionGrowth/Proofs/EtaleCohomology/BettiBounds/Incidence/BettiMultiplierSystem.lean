/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierSystemStep

/-! The finite-level relative form of the Lagrange multiplier calculation
in Katz, Lemma 13, for an arbitrary finite list of equations. -/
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

/-- Tensor the input with one copy of the affine-line top factor for each equation. -/
def multiplierTopTwist {C : Type*} [Category* C] [MonoidalCategory C] (T : C) : ℕ → C → C
  | 0, G => G
  | r+1, G => multiplierTopTwist T r (T ⊗ G)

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

include nt odd in
/-- Compact integration of the entire affine space of multipliers equals
compact integration on the common zero scheme, also after a further
finite-type affine map. Both compactifications can be chosen independently. -/
theorem multiplierSystem_eliminate (P : CommAlgCat.{0} L) (r : ℕ)
    (S : CommAlgCat.{0} L) (v : P →ₐ[L] S) [h : LocallyOfFiniteType (spec v)]
    (a : Fin r → S) (b : S) (G : Mod P) (hG : IsLocallyFreeEtaleModule (Rₙ) G)
    (d : ℤ) (jX : CompactificationOf (Over.mk (spec ((multiplierGround S r).comp v))))
    (jZ : CompactificationOf (Over.mk (spec ((multiplierZeroMap r S a).comp v)))) :
    Nonempty ((shr (spec ((multiplierGround S r).comp v)) jX).obj ((single d).obj
      (weight (spec ((multiplierGround S r).comp v)) G (multiplierLinearPhase r a b))) ≅
      (shr (spec ((multiplierZeroMap r S a).comp v)) jZ).obj ((single (d + 2 * r)).obj
        (weight (spec ((multiplierZeroMap r S a).comp v))
          (multiplierTopTwist ((pb (Spec.algebraMap L P)).obj (topLine)) r G) (multiplierZeroMap r S a b)))) := by
  induction r generalizing S G d with
  | zero =>
    have : LocallyOfFiniteType (spec ((multiplierGround S 0).comp v)) := h
    simpa only [Nat.cast_zero, mul_zero, add_zero] using
      ⟨multiplierTransport (Rₙ) rfl jX jZ (Iso.refl _) d⟩
  | succ r ih =>
    let q := multiplierSectionMap S (a 0)
    let U := multiplierSection S (a 0)
    let t : Fin r → S := fun i ↦ a i.succ
    let w := (multiplierGround U r).comp (q.comp v)
    have qft : LocallyOfFiniteType (spec q) := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective
    have hqv : LocallyOfFiniteType (spec (q.comp v)) := by
      rw [multiplierSpec_comp]
      exact MorphismProperty.comp_mem _ _ _ qft h
    have : LocallyOfFiniteType (spec w) := by
      change LocallyOfFiniteType (spec ((multiplierGround U r).comp (q.comp v)))
      rw [multiplierSpec_comp]
      exact MorphismProperty.comp_mem _ _ _ (multiplierGroundSpec_finiteType r U) hqv
    have : QuasiCompact (spec w) := quasiCompact_of_compactSpace _
    let jMid : CompactificationOf (Over.mk (spec w)) := Nonempty.some IsCofiltered.nonempty
    let G' := (pb (Spec.algebraMap L P)).obj (topLine) ⊗ G
    have free : IsLocallyFreeEtaleModule (Rₙ) G' :=
      isLocallyFreeEtaleModule_tensor (Rₙ) (isLocallyFreeEtaleModule_inverseImage (Rₙ) _
        (isLocallyFreeEtaleModule_homology_two_derivedLowerShriek_tensorUnit L (Rₙ)
          (orderTraceLevel_cardUnit ι ψ L n odd) j₀)) hG
    obtain ⟨first⟩ := multiplierSystem_first ι ψ L n B o j₀ odd nt P S v r a b G hG d jX jMid
    obtain ⟨next⟩ := ih U (q.comp v) (fun i ↦ q (t i)) (q b) G' free (d+2) jMid jZ
    have deg : d + 2 * ((r+1 : ℕ) : ℤ) = d + 2 + 2 * r := by omega
    rw [deg]
    exact ⟨first ≪≫ next⟩

include odd nt in
/-- The entire relative complex is the ordinary direct image from the common
zero scheme in degree `2r`, with the original phase and `r` top factors. -/
theorem multiplierSystem_fromClosed (S : CommAlgCat.{0} L) (r : ℕ)
    (a : Fin r → S) (b : S) (G : Mod S) (hG : IsLocallyFreeEtaleModule (Rₙ) G)
    (j : CompactificationOf (Over.mk (spec (multiplierGround S r)))) :
    Nonempty ((shr (spec (multiplierGround S r)) j).obj ((single 0).obj
      (weight (spec (multiplierGround S r)) G (multiplierLinearPhase r a b))) ≅
      (single (2 * (r : ℤ))).obj ((etaleModuleDirectImage.{0,0} (Rₙ) (spec (multiplierZeroMap r S a))).obj
        (weight (spec (multiplierZeroMap r S a))
          (multiplierTopTwist ((pb (Spec.algebraMap L S)).obj (topLine)) r G) (multiplierZeroMap r S a b)))) := by
  let i := spec (multiplierZeroMap r S a)
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ (multiplierZeroMap_surjective r S a)
  have h : LocallyOfFiniteType (spec (AlgHom.id L S)) := by
    change LocallyOfFiniteType (Spec.map (𝟙 (CommRingCat.of S)))
    rw [Spec.map_id]; infer_instance
  let jc := CompactificationOf.ofProper i
  let M := weight i (multiplierTopTwist ((pb (Spec.algebraMap L S)).obj (topLine)) r G) (multiplierZeroMap r S a b)
  let e := (multiplierSystem_eliminate ι ψ L n B o j₀ odd nt S r S (AlgHom.id L S) a b G hG 0 j jc).some
  let s := (single (2 * (r : ℤ))).obj M
  have e₀ : (shr (spec (multiplierGround S r)) j).obj ((single 0).obj
      (weight (spec (multiplierGround S r)) G (multiplierLinearPhase r a b))) ≅ (shr i jc).obj s := by
    simpa only [zero_add, AlgHom.comp_id] using e
  exact ⟨e₀ ≪≫ (derivedLowerShriekOfProperIso (Rₙ) i).app s ≪≫
    ((Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso (etaleModuleDirectImage.{0,0} (Rₙ) i)
      (2 * (r : ℤ))).app M).symm⟩

end DimensionGrowth.BettiPhaseGraph
