/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderTensorLift
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderTraceDiagram
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiConstructibleCoefficients
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientAnnihilator

/-! Finite exponent and small coefficients for the original additive
section diagram and for its tensor with the pulled-back Kummer line. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier EtaleCompactSections EtaleLinearHom
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "M₀" => ModuleCat.{0} (O)
local notation "up" X:arg => sheafCompose (Scheme.smallEtaleTopology X) (ModuleCat.uliftFunctor.{1,0} (O))
variable (L : Type) [Field L] [Fintype L] [Algebra k L] {A : Type} [CommRing A] [Nontrivial A]
  [Algebra L A] (r : A)
local notation "V" => Spec (CommRingCat.of A)
local notation "T" => orderTraceDiagram ι ψ L r

theorem orderTraceDiagram_exponent (n : ℕ) : 2^n • 𝟙 ((T).obj (op n))=0 := by
  let I := Ideal.span ({(2:O)} : Set (O))
  let Q := Ideal.Quotient.mk (I^n)
  have zero : ((2^n:ℕ):characterOrderLevel ι ψ n)=0 := by
    change ((2^n:ℕ):((O) ⧸ I^n))=0
    rw [←map_natCast Q,Ideal.Quotient.eq_zero_iff_mem]
    change ((2^n:ℕ):O) ∈ (Ideal.span ({(2:O)} : Set (O)))^n
    rw [Ideal.span_singleton_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact Ideal.subset_span (Set.mem_singleton _)
  apply coefficientAnnihilator_map (restrictCoeff (V) Q)
  exact coefficientAnnihilator_of_ring _ zero

theorem signedOrderTrace_smallLevel {Y : Scheme.{0}} (p : (V) ⟶ Y) (N : ModSheaf Y (O)) (n : ℕ) :
    let Z := ((T) ⋙ up (V) ⋙ tensorRight ((etaleModuleInverseImage.{0,0} (O) p).obj ((up Y).obj N))).obj (op n)
    ∃ G : ModSheaf (V) (O),2^n • 𝟙 G=0 ∧ Nonempty ((up (V)).obj G ≅ Z) := by
  let C := (arithmeticPullback p (M₀)).obj N
  let H := tensorCoefficientRight C
  refine ⟨H.obj ((T).obj (op n)),coefficientAnnihilator_map H (orderTraceDiagram_exponent ι ψ L r n),?_⟩
  let eq := (liftedModuleInverseImage (O) p).app N
  exact ⟨(liftedTensorCoefficientRight (O) C).app ((T).obj (op n)) ≪≫
    (Iso.refl _ ⊗ᵢ eq.symm)⟩

end DimensionGrowth.BettiPhaseGraph
