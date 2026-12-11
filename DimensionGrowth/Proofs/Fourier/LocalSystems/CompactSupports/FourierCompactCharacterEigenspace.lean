/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseDirectProjector
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseDirectProjector
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagramComparison
import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactDualEvaluation

/-! The compact étale cohomology of an Artin–Schreier character on its full
affine chart, as the corresponding eigenspace on the finite direct image. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Fourier
open ArtinSchreierTwist EtaleCompactSections EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Linear
variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (Λ : Type) [CommRing Λ] (d : ℕ)

/-- Scalar multiplication on the sheaf acts as the same scalar on its compact
cohomology with coefficients in any commutative ring. -/
theorem compactModuleFunctor_linear : (fourierCompactModuleFunctor j Λ d).Linear Λ := by
  apply (Functor.linear_iff ..).mpr
  intro M a
  apply ModuleCat.hom_ext
  ext x
  change compactEvaluation j (a • 𝟙 M) d x = a • x
  have h := compactEvaluation_scalar j (𝟙 M) a d x
  rw [Category.comp_id] at h
  rw [← h]
  exact ConcreteCategory.congr_hom ((fourierCompactModuleFunctor j Λ d).map_id M) (a • x)
end Linear

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A] [Nontrivial A] (r : A)
    (Λ : Type) [CommRing Λ]
local notation "et" => (finiteEtale_fibre k A r).1
local notation "V" => siteObject k r (et)
local notation "M" => ModuleCat.{0} Λ
local notation "L" => (constantSheaf (V).left.smallEtaleTopology (M)).obj (ModuleCat.of Λ Λ)
local notation "D" => (etaleModuleDirectImage (V).hom Λ).obj (L)
local notation "dIso" => directIso (k := k) r Λ
local notation "sh" => presheafToSheaf (Spec (.of A)).smallEtaleTopology (M)

private theorem phaseInverseDeck_comp (a b : k) :
    phaseInverseDeck r Λ a ≫ phaseInverseDeck r Λ b = phaseInverseDeck r Λ (a+b) := by
  apply (cancel_epi (dIso).hom).mp
  rw [← Category.assoc,← directIso_deck,Category.assoc,← directIso_deck,← Category.assoc,
    ← Functor.map_comp,← Functor.map_comp,siteDeck_comp_add,directIso_deck]

variable {X : Scheme.{0}} (j : Spec (.of A) ⟶ X) [IsOpenImmersion j] (d : ℕ)
    (ψ : AddChar k Λ) (unit : IsUnit (Fintype.card k : Λ))
local notation "H" => fourierCompactModuleFunctor j Λ d
local notation "χ" => characterSheaf r (et) ψ

/-- The operator for a translation is weighted by the specified character.
The underlying geometric deck pullback is by the inverse translation. -/
def compactPhaseCharacterSpace : Submodule Λ ((H).obj (D)) :=
  ⨅ a : k, (ψ a • ((H).map (phaseInverseDeck r Λ a)).hom).fixedSubmodule

private def splitDeckSpace {I : Type} [AddGroup I] [Fintype I] {B : Type} [CommRing B]
    {E N : ModuleCat.{0} B} (ret : Retract E N) (T : I → Module.End B N)
    (c : B) (inv : c * (Fintype.card I : B) = 1)
    (proj : ret.i.hom.comp ret.r.hom = c • ∑ a : I, T a)
    (comp : ∀ a b, (T a).comp (T b) = T (b+a)) :
    E ≃ₗ[B] (⨅ a : I, (T a).fixedSubmodule : Submodule B N) := by
  have split (x : E) : ret.r (ret.i x) = x := ConcreteCategory.congr_hom ret.retract x
  have fixed (a : I) : (T a).comp (c • ∑ b : I, T b) = c • ∑ b : I, T b := by
    rw [LinearMap.comp_smul]
    change c • (T a * ∑ b : I, T b) = _
    rw [Finset.mul_sum]
    change c • ∑ b : I, (T a).comp (T b) = _
    simp_rw [comp]
    exact congrArg (c • ·) (Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ ↦ rfl)
  have range : LinearMap.range ret.i.hom = ⨅ a : I, (T a).fixedSubmodule := by
    ext y
    change (∃ x, ret.i x = y) ↔ y ∈ ⨅ a : I, (T a).fixedSubmodule
    simp only [Submodule.mem_iInf,LinearMap.mem_fixedSubmodule_iff]
    constructor
    · rintro ⟨x,rfl⟩ a
      have eq := LinearMap.congr_fun (fixed a) (ret.i x)
      rw [← proj] at eq
      simpa only [LinearMap.comp_apply,split] using eq
    · intro hy
      refine ⟨ret.r y,?_⟩
      change (ret.i.hom.comp ret.r.hom) y = _
      rw [proj]
      simp only [LinearMap.smul_apply,LinearMap.sum_apply,hy,Finset.sum_const,Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul B,smul_smul,inv,one_smul]
  exact (LinearEquiv.ofInjective ret.i.hom (Function.LeftInverse.injective split)).trans (LinearEquiv.ofEq _ _ range)

set_option maxHeartbeats 1600000 in
/-- In every degree, over the original coefficient ring, compact cohomology of
the character is exactly the simultaneous character space on the covering sheaf. -/
def compactPhaseCharacterEquiv :
    (H).obj (χ) ≃ₗ[Λ] compactPhaseCharacterSpace r Λ j d ψ := by
  letI := compactModuleFunctor_linear j Λ d
  let ret := (phaseDirectRetract r Λ ψ unit).map (H)
  let T (a : k) := ψ a • ((H).map (phaseInverseDeck r Λ a)).hom
  let c : Λ := ↑(unit.unit⁻¹)
  have inv : c * (Fintype.card k : Λ) = 1 := by
    rw [← unit.unit_spec]
    exact unit.unit.inv_mul
  have pr : ret.r ≫ ret.i = c • ∑ a : k, ψ a • (H).map (phaseInverseDeck r Λ a) := by
    change (H).map _ ≫ (H).map _ = _
    rw [← Functor.map_comp,phaseDirectRetract_projector,Functor.map_smul,Functor.map_sum]
    simp only [Functor.map_smul,c]
  have proj : ret.i.hom.comp ret.r.hom = c • ∑ a : k, T a := by
    simpa only [ModuleCat.hom_comp,ModuleCat.hom_smul,ModuleCat.hom_sum,T] using congrArg ModuleCat.Hom.hom pr
  apply splitDeckSpace ret T c inv proj
  intro a b
  dsimp only [T]
  have h := congrArg (fun f ↦ ((H).map f).hom) (phaseInverseDeck_comp r Λ b a)
  rw [Functor.map_comp,ModuleCat.hom_comp] at h
  calc
    _ = (ψ a * ψ b) • (((H).map (phaseInverseDeck r Λ a)).hom.comp ((H).map (phaseInverseDeck r Λ b)).hom) := by rw [LinearMap.smul_comp,LinearMap.comp_smul,smul_smul]
    _ = _ := by rw [h,← AddChar.map_add_eq_mul,add_comm a b]


end DimensionGrowth.Fourier
