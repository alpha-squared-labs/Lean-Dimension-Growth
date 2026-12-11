/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionCompactAmplitude
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionChartDimension
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionTowerLevels
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAmbientSectionBounds

/-! Vanishing outside degrees zero through twice the ambient dimension on
the actual integral order towers used for both kinds of section flag. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier EtaleCompactSections EtaleLinearHom
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel multiplierRing_nontrivial
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] [Algebra L (Alg k)] {m n : ℕ}
local notation "Ω" => Alg k
local notation "O" => ↥(characterOrder ι ψ)
variable (h : Poly (Alg k) m)
local notation "chart" => multiplierChartAlgebra (L:=L) h
local notation "Aₙ" => ↥(multiplierRing (chart) n)
local notation "up" A:arg => sheafCompose (Spec (.of A)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "pr" => multiplierSpec (multiplierGround (chart) n)
local notation "g" => multiplierSpec (V:=CommAlgCat.of L Ω) (W:=chart) (multiplierChartGround (L:=L) h)
local notation "T" a:arg => orderTraceDiagram ι ψ L a ⋙ up (Aₙ)

theorem ambientSectionRank_outside [Nontrivial (chart)] (odd : ringChar k≠2) (a : Aₙ)
    (j : CompactificationOf (Over.mk ((pr) ≫ (g)))) (q : ℤ) (out : q<0 ∨ 2*((m+n:ℕ):ℤ)<q) :
    multiplierCompactOrderRank ι ψ ((pr) ≫ (g)) j q (T a)=0 ∧
      ∀ N : ModSheaf (Spec (.of (chart))) (O),multiplierCompactOrderRank ι ψ ((pr) ≫ (g)) j q
        ((T a) ⋙ tensorRight ((etaleModuleInverseImage.{0,0} (O) (pr)).obj ((up (chart)).obj N)))=0 := by
  rcases out with low | high
  · exact ⟨multiplierCompactOrderRank_negative ι ψ _ _ _ q low,
      fun N ↦ multiplierCompactOrderRank_negative ι ψ _ _ _ q low⟩
  let : NeZero (2:Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  have : LocallyOfFiniteType (pr) := multiplierGroundSpec_finiteType n (chart)
  have : LocallyOfFiniteType (g) := multiplierChartGround_finiteType (L:=L) h
  let d := q.toNat
  have deg : (d:ℤ)=q := by dsimp [d]; omega
  have hi : 2*(m+n)<d := by omega
  rw [←deg]
  have dim := multiplierChart_ambientDimension (L:=L) h n
  constructor
  · apply multiplierCompactOrderRank_above ι ψ _ _ _ dim hi
    intro c
    exact ⟨_,c.unop,orderTraceDiagram_exponent ι ψ L a c.unop,⟨Iso.refl _⟩⟩
  · intro N
    apply multiplierCompactOrderRank_above ι ψ _ _ _ dim hi
    intro c
    obtain ⟨G,ann,eq⟩ := signedOrderTrace_smallLevel ι ψ L a (pr) N c.unop
    exact ⟨G,c.unop,ann,eq⟩

end DimensionGrowth.BettiPhaseGraph
