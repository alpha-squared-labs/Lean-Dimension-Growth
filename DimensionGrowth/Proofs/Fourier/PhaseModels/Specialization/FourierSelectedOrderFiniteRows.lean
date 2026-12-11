/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedOrderTorsion
import Mathlib.RingTheory.Ideal.Quotient.Index

/-! Finite values for the finitely generated, locally constant rows on the
original character order. The actual positive precision gives their exponent. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem finiteConstantQuotient (R : Type) [CommRing R] (n : ℕ)
    [Finite (R ⧸ Ideal.span ({(n : R)} : Set R))] (M : ModuleCat.{1} R) (fg : ModuleCat.isFG R M) :
    Finite (cokernel (n • 𝟙 M) : ModuleCat.{1} R) := by
  let I := Ideal.span ({(n : R)} : Set R)
  have : Module.Finite R M := (ModuleCat.isFG_iff _).mp fg
  have eq : LinearMap.range (n • 𝟙 M).hom = I • (⊤ : Submodule R M) := by
    rw [show I = Ideal.span ({(n : R)} : Set R) from rfl,Submodule.ideal_span_singleton_smul]
    ext x
    rw [Submodule.mem_smul_pointwise_iff_exists]
    change (∃ y : M, n • y = x) ↔ ∃ y : M, y ∈ (⊤ : Submodule R M) ∧ (n:R) • y = x
    simp [Nat.cast_smul_eq_nsmul]
  let e := (ModuleCat.cokernelIsoRangeQuotient (n • 𝟙 M)).toLinearEquiv
  have : Finite (M ⧸ LinearMap.range (n • 𝟙 M).hom) := by
    rw [eq]
    exact Submodule.finite_quotient_smul I Module.Finite.fg_top
  exact Finite.of_injective e e.injective

/-- A locally constant sheaf of finitely generated modules annihilated by
an integer with finite residue ring is locally constant with finite values.
The local finite models are cokernels on each trivializing chart. -/
theorem orderLisse_finiteValues (R : Type) [CommRing R] (n : ℕ)
    [Finite (R ⧸ Ideal.span ({(n : R)} : Set R))]
    (B : BigEtaleSite.{0}) (Z : B.Scheme) (F : Sheaf (SmallEtale.topology B Z.obj Z.property) (ModuleCat.{1} R))
    (lc : IsFiniteTypeLocallyConstant R (SmallEtale.topology B Z.obj Z.property) F)
    (ann : n • 𝟙 F = 0) : IsFiniteLocallyConstant (SmallEtale.topology B Z.obj Z.property) F := by
  let J := SmallEtale.topology B Z.obj Z.property
  constructor
  intro U
  obtain ⟨I,V,g,cov,models⟩ := lc U
  refine ⟨I,V,g,cov,fun i ↦ ?_⟩
  obtain ⟨M,fg,⟨e⟩⟩ := models i
  let C := constantSheaf (J.over (V i)) (ModuleCat.{1} R)
  let P := J.overPullback (ModuleCat.{1} R) (V i)
  have : C.Additive := by dsimp [C, constantSheaf]; infer_instance
  have : PreservesFiniteColimits C := by dsimp [C, constantSheaf]; exact comp_preservesFiniteColimits _ _
  have : P.Additive := ⟨by intros; rfl⟩
  have zero : C.map (n • 𝟙 M) = 0 := by
    rw [C.map_nsmul,C.map_id]
    exact coefficientAnnihilator_epi e.inv (coefficientAnnihilator_map P ann)
  exact ⟨cokernel (n • 𝟙 M),finiteConstantQuotient R n M fg,
    ⟨PreservesCokernel.iso C (n • 𝟙 M) ≪≫ cokernelIsoOfEq zero ≪≫ cokernelZeroIsoTarget ≪≫ e⟩⟩

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    (r u : A) (T : Deligne.OpenClosedCut (Spec (.of A))) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (et : Algebra.Etale A (KummerSign.Cover u)) (B : BigEtaleSite.{0}) (Z : B.Scheme)
    (f : Spec (.of A) ⟶ Z.obj) (j : CompactificationOf (Over.mk f)) (i : ℕ) (d : ℕᵒᵖ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "G" => (selectedOrderDiagram r u T ι ψ et).obj d
local notation "H" => lowerShriekHomology (O) f j (i:ℤ)
local notation "P" => etaleModuleInverseImage.{0,0} (O) (𝟙 Z.obj)
local notation "J" => SmallEtale.topology B Z.obj Z.property
local notation "E" => (SmallEtale.sheafEquiv B Z.obj Z.property (ModuleCat.{1} (O))).inverse
local notation "row" => (selectedOrderCohomology r u T ι ψ et B Z f j i).obj d
local notation "ab" => sheafCompose (J) (forget₂ (ModuleCat.{1} (O)) AddCommGrpCat.{1})

/-- The compact row used by the constructible signed witness has finite
additive values as soon as its computed compact image is order-lisse. -/
theorem selectedOrderCohomology_finiteOfLisse
    (lc : IsFiniteTypeLocallyConstant (O) Z.obj.smallEtaleTopology
      (PhasePair.relativeCompactCohomology (O) f j (G) (i:ℤ))) :
    isFiniteLocallyConstantAbelianSheaf.{0,1,1} (J) ((ab).obj (row)) := by
  let n := 2^(d.unop+1)
  have : Finite ((O) ⧸ Ideal.span ({(n : O)} : Set (O))) := by
    simpa only [characterOrderLevel,n,Nat.cast_pow,Nat.cast_ofNat,Ideal.span_singleton_pow] using
      (characterOrderLevel_finite ι ψ (d.unop+1))
  have h₀ := isFiniteTypeLocallyConstant_congr _ _ ((lowerShriekHomologyIsoSingle (O) f j (i:ℤ)).app (G)).symm lc
  have h₁ := Katz.finiteTypeLisse_inverseImage (𝟙 Z.obj) (O) _ h₀
  have l := (SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_inverse_iff B Z (O) _).2 h₁
  let F := (H) ⋙ (P) ⋙ (E)
  have : (E).Additive := (E).additive_of_preserves_binary_products
  have ann := coefficientAnnihilator_map F (selectedOrderDiagram_exponent r u T ι ψ et d)
  exact isFiniteLocallyConstant_forget₂Module (J) (O) (row) (orderLisse_finiteValues (O) n B Z (row) l ann)

end DimensionGrowth.Fourier
