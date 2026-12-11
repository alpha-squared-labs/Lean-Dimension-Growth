/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineCoverVanishingSmooth
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionTowerLevels

/-! The compact order ranks and the Stacks multiplier ranks for the original
Kummer sign pulled back from a parameter scheme. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier EtaleCompactSections EtaleLinearHom
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] {A P : Type} [CommRing A] [Nontrivial A] [Algebra L A]
    [CommRing P] [Algebra P A]
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [NeZero (2:Ω)] [Algebra L Ω] [Algebra Ω A] [Algebra.FiniteType Ω A]
    [PreconnectedSpace (Spec (.of A))]
local notation "O" => ↥(characterOrder ι ψ)
local notation "pr" => Spec.algebraMap P A
local notation "up" S:arg => sheafCompose (Spec (.of S)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))

theorem smoothAffine_multiplierRanks_below (f : Spec (.of A) ⟶ Spec (.of Ω)) (baseEq : Spec.algebraMap Ω A = f)
    (d : ℕ) [SmoothOfRelativeDimension d (Spec.algebraMap Ω A)] (j : CompactificationOf (Over.mk f))
    (odd : ringChar k ≠ 2) (r : A) (u : P) (hu : IsUnit u) (q : ℕ) (low : q < d) :
    let T := orderTraceDiagram ι ψ L r ⋙ up A
    multiplierCompactOrderRank ι ψ f j q T = 0 ∧ ∀ et : Algebra.Etale P (KummerSign.Cover u),
      let N := (up P).obj (KummerSign.signSheaf u et (O))
      multiplierCompactOrderRank ι ψ f j q (T ⋙ tensorRight ((etaleModuleInverseImage.{0,0} (O) (pr)).obj N)) = 0 := by
  intro T
  let C := TauCeti.Compactification.ofHom j.immersion j.toBase (f:=f) j.obj.hom.w
  let J := TauCeti.Compactification.ofHom j.immersion j.toBase (f:=Spec.algebraMap Ω A) (j.obj.hom.w.trans baseEq.symm)
  let D := orderTraceDiagram ι ψ L r
  constructor
  · exact (orderSystemRank_eq_multiplierRank ι ψ C q D).symm.trans (smoothAffine_orderRank_below ι ψ L Ω r d J odd q low)
  · intro et
    let v := algebraMap P A u
    have hv : IsUnit v := hu.map (algebraMap P A)
    have two : IsUnit (2:A) := by simpa only [map_ofNat] using (NeZero.ne (2:Ω)).isUnit.map (algebraMap Ω A)
    let et' := (KummerSign.cover_finiteEtale v hv two).1
    let N := KummerSign.signSheaf u et (O)
    let N' := KummerSign.signSheaf v et' (O)
    let a := ((liftedModuleInverseImage (O) (pr)).app N) ≪≫ (up A).mapIso (KummerSign.signSheaf_baseChange u v rfl et et' (O))
    let e := Functor.isoWhiskerLeft T ((curriedTensor _).flip.mapIso a) ≪≫
      Functor.isoWhiskerLeft D (liftedTensorCoefficientRight (O) N').symm
    let D' := D ⋙ tensorCoefficientRight N'
    exact (multiplierCompactOrderRank_congr ι ψ f f j j q q _ (D' ⋙ up A)
      (Functor.isoWhiskerRight e (multiplierCompactDegree (O) f j q))).trans
      ((orderSystemRank_eq_multiplierRank ι ψ C q D').symm.trans (smoothAffine_signedOrderRank_below ι ψ L Ω r d J odd q low v hv et'))

end DimensionGrowth.BettiPhaseGraph
