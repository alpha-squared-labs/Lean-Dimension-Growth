/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderArithmeticChart
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedOrderTower

/-! Comparison on a Cartesian affine chart with its actual quadratic sign line. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k L A : Type} [Field k] [Fintype k] [Field L] [Fintype L] [Algebra k L]
  [CommRing A] [Nontrivial A] [Algebra L A] [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))]
  [IsNoetherianRing A] [ConnectedSpace (Spec (.of A))]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (P u : A) (hu : IsUnit u) (two : IsUnit (2:A)) (x : GeometricPoint (Spec (.of A)))
  (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of A)))
  [adj : ∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (2^(n+1)))) (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2^(n+1))))]
  [shT : ∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property)
    (ModuleCat.{1} (ZMod (2^(n+1))))]
  (j : CompactificationOf (Over.mk (Spec.algebraMap L A)))
local notation "O" => ↥(characterOrder ι ψ)
local notation "Kχ" => ↥(characterCoefficientField ι ψ)
local notation "V" => B.obj (Spec (.of A)) hA
local instance signedArithmeticChartNoetherian : IsNoetherian (B.obj (Spec (.of A)) hA).obj := inferInstanceAs (IsNoetherian (Spec (.of A)))
local notation "F" => signedOrderAdicSheaf (L:=L) ι ψ P u hu two x B hA
local notation "f" => Spec.algebraMap L A
local notation "tower" => LAdicSheaf.padicTower B (V) 2 (F)
local notation "χ" => (coefficientCharacter ι ψ).compAddMonoidHom (Algebra.trace k L).toAddMonoidHom

variable {Ω S : Type} [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] [IsAlgClosure L Ω]
  [CommRing S] [Nontrivial S] [Algebra L S] [IsNoetherian (Spec (.of S))]
  (φ : A →ₐ[L] S) (g : Spec (.of S) ⟶ Spec (.of Ω)) [QuasiCompact g]
local notation "π" => Spec.map (CommRingCat.ofHom φ.toRingHom)
local notation "up" => sheafCompose (Spec (.of S)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
variable (s v : S) (hs : φ P = s) (hv : φ u = v) (ev : Algebra.Etale S (KummerSign.Cover v))
local notation "T" => orderTraceDiagram ι ψ L s ⋙ (up) ⋙ tensorRight ((up).obj (KummerSign.signSheaf v ev (O)))

include hs hv in
theorem signedPhase_geometricRank_onChart (sq : IsPullback (π) g (f) (specAlgebraMap L Ω))
    (odd : ringChar k ≠ 2) :
    ∃ J : CompactificationOf (Over.mk g), ∀ i : ℕ,
      multiplierCompactOrderRank ι ψ g J (i:ℤ) (T) =
        signedPhase_coefficientRank 2 P u hu two (χ) x B hA j (i:ℤ) := by
  let eu := (KummerSign.cover_finiteEtale u hu two).1
  exact orderRank_onCartesianChart (k:=k) (L:=L) (adj:=adj) (shV:=shV) (shT:=shT) ι ψ B hA j φ g sq (F) (T)
    (signedOrderAdic_geometricTowerIso (L:=L) ι ψ P u hu two eu x B hA φ s v hs hv ev odd) _
    (fun i ↦ signedOrderAdicSheaf_finrank (L:=L) ι ψ P u hu two x B hA j (i:ℤ))

end DimensionGrowth.BettiPhaseGraph
