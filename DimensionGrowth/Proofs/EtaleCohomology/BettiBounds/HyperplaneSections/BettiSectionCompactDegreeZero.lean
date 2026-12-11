/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionCompactAmplitude
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionChartBoundary
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionLisseLevels

/-! Compact degree zero of both original section coefficient towers on
every nonempty principal chart in positive base dimension. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier EtaleCompactSections EtaleLinearHom
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel multiplierRing_nontrivial
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "up" X:arg => sheafCompose (Scheme.smallEtaleTopology X) (ModuleCat.uliftFunctor.{1,0} (O))

theorem multiplierCompactOrderRank_zero_of_boundary {Ω : Type} [Field Ω] {X : Scheme.{0}}
    [PreirreducibleSpace X] (f : X ⟶ Spec (.of Ω)) (j : CompactificationOf (Over.mk f))
    (boundary : ∃ x ∈ closure (Set.range j.immersion),x ∉ Set.range j.immersion)
    (T : ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) X)
    (small : ∀ a : ℕᵒᵖ,∃ G : ModSheaf X (O), G.IsLocallyConstantIn X.smallEtaleTopology (fun _ ↦ True) ∧
      Nonempty ((up X).obj G ≅ T.obj a)) : multiplierCompactOrderRank ι ψ f j 0 T=0 := by
  apply multiplierCompactOrderRank_zero_of_levels
  intro a
  obtain ⟨G,loc,⟨e⟩⟩ := small a
  have z := compactDegreeZero (X:=X) j.immersion boundary G loc
  have zg : IsZero ((fourierCompactModuleFunctor j.immersion (O) 0).obj G) :=
    @ModuleCat.isZero_of_subsingleton _ _ _ z
  let H := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} (O) X) (0:ℤ) ⋙
    compactlySupportedCohomologyGroup.{0,0} Ω f j (O) 0
  let cmp := (EndpointOrthogonality.compactModuleComparison (O) Ω f j 0).app G
  exact (((ModuleCat.uliftFunctor.{1,0} (O)).map_isZero zg).of_iso cmp.symm).of_iso (H.mapIso e).symm

variable (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra L (Alg k)] {m n : ℕ}
local notation "Ω" => Alg k
variable (h : Poly (Alg k) m)
local notation "S" => multiplierChartAlgebra (L:=L) h
local notation "Aₙ" => ↥(multiplierRing (S) n)
local notation "ambient" => Spec (CommRingCat.of (Aₙ))
local notation "U" => Spec (CommRingCat.of (S))
local notation "p" => multiplierSpec (multiplierGround (S) n)
local notation "g" => multiplierSpec (V:=CommAlgCat.of L Ω) (W:=S) (multiplierChartGround (L:=L) h)
local notation "l" => algebraMap (Poly Ω m) (Localization.Away h)
local notation "T" r:arg => orderTraceDiagram ι ψ L r ⋙ up (ambient)

theorem ambientSectionRank_degreeZero [Nontrivial (S)] (pos : 0 < m) (odd : ringChar k≠2) (r : Aₙ)
    (j : CompactificationOf (Over.mk ((p) ≫ (g)))) :
    multiplierCompactOrderRank ι ψ ((p) ≫ (g)) j 0 (T r)=0 ∧
      ∀ et : Algebra.Etale (S) (KummerSign.Cover ((l) h)),let N := KummerSign.signSheaf ((l) h) et (O)
        multiplierCompactOrderRank ι ψ ((p) ≫ (g)) j 0
          ((T r) ⋙ tensorRight ((etaleModuleInverseImage.{0,0} (O) (p)).obj ((up (U)).obj N)))=0 := by
  have unit : IsUnit ((l) h) := IsLocalization.Away.algebraMap_isUnit h
  have nz : h≠0 := fun z ↦ unit.ne_zero (z ▸ map_zero (l))
  have : IsDomain (S) := Localization.Away.isDomain nz
  have : IsDomain (Aₙ) := Function.Injective.isDomain (multiplierCoordinates (S) n).symm.toRingHom (multiplierCoordinates (S) n).symm.injective
  have bd := multiplierChart_boundary (L:=L) h nz pos n j
  constructor
  · apply multiplierCompactOrderRank_zero_of_boundary ι ψ _ _ bd
    intro c
    exact ⟨_,orderTraceDiagram_locallyConstant ι ψ L r c.unop,⟨Iso.refl _⟩⟩
  · intro et
    apply multiplierCompactOrderRank_zero_of_boundary ι ψ _ _ bd
    intro c
    have two : IsUnit (2:Ω) := by simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k Ω)
    exact signedOrderTrace_locallyConstant ι ψ L r (p) _ (sectionSign_locallyConstant Ω (O) two ((l) h) unit et) c.unop

end DimensionGrowth.BettiPhaseGraph
