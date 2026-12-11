/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerCompactTransfer
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerSignStalk
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagramComparison
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCharacterFlat

/-! The same sign transfer on the inverse limit of the actual Artin–Schreier
coefficient tower, followed by specialization at the original additive
character. Division by two takes place in the characteristic-zero field. -/

@[expose] public noncomputable section
open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
namespace DimensionGrowth.KummerSign
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} {R : Type} [CommRing R]
local notation "J" => X.smallEtaleTopology
local notation "M" => ModuleCat.{0} R
local notation "Pr" => X.Etaleᵒᵖ ⥤ M
local notation "Sh" => Sheaf J M

/-- For a fixed inverse system, tensor a single sheaf with the entire
system before applying any cohomological operation. -/
def tensorDiagram (D : ℕᵒᵖ ⥤ Sh) : Sh ⥤ ℕᵒᵖ ⥤ Sh :=
  sheafToPresheaf J M ⋙ (curriedTensor (Pr)).flip ⋙
    (Functor.whiskeringLeft _ _ _).obj (D ⋙ sheafToPresheaf J M) ⋙
    (Functor.whiskeringRight _ _ _).obj (presheafToSheaf J M)

instance (D : ℕᵒᵖ ⥤ Sh) : (tensorDiagram D).Additive := by
  have : (curriedTensor (Pr)).flip.Additive := ⟨fun {U V} a b ↦ by
    apply NatTrans.ext
    funext P
    apply NatTrans.ext
    funext W
    change P.obj W ◁ (a.app W + b.app W) = P.obj W ◁ a.app W + P.obj W ◁ b.app W
    exact MonoidalPreadditive.whiskerLeft_add _ _⟩
  unfold tensorDiagram
  infer_instance

abbrev AffineModules (A R : Type) [CommRing A] [CommRing R] :=
  Sheaf (Spec (CommRingCat.of A)).smallEtaleTopology (ModuleCat.{0} R)

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
variable (r : A) {S : Scheme.{0}} (j : (Spec (CommRingCat.of A)) ⟶ S) [IsOpenImmersion j]

/-- A coefficient sheaf is tensored with the very same integral regular
tower as the polynomial phase. An additive cut may impose an arbitrary
constructible mask before compactification. -/
def compactAdicFunctor (cut : (AffineModules A (Integral k)) ⥤ (AffineModules A (Integral k))) (i : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    (AffineModules A (Integral k)) ⥤ ModuleCat.{0} Coeff :=
  tensorDiagram (fourierIntegralLevelDiagram (k := k) r) ⋙
    (Functor.whiskeringRight _ _ _).obj (cut ⋙ fourierCompactModuleFunctor j (Integral k) i) ⋙
    lim ⋙ ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)

instance (cut : (AffineModules A (Integral k)) ⥤ (AffineModules A (Integral k))) [cut.Additive] (i : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    (compactAdicFunctor r j cut i ι ψ).Additive := by
  let L : (ℕᵒᵖ ⥤ ModuleCat.{0} (Integral k)) ⥤ ModuleCat.{0} (Integral k) := lim
  let : PreservesBinaryBiproducts L := preservesBinaryBiproducts_of_preservesBinaryProducts _
  let : L.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let E := ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)
  let : E.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj (specialize k ι ψ)).isLeftAdjoint
  let : PreservesBinaryBiproducts E := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  let : E.Additive := Functor.additive_of_preservesBinaryBiproducts _
  change (tensorDiagram _ ⋙ (Functor.whiskeringRight _ _ _).obj _ ⋙ L ⋙ E).Additive
  infer_instance

variable (u : A) (et : Algebra.Etale A (Cover u)) (cut : (AffineModules A (Integral k)) ⥤ (AffineModules A (Integral k))) [cut.Additive]
  (i : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)

local notation "H" => compactAdicFunctor r j cut i ι ψ

/-- Retraction after integral inverse limit and specialization, in every
compact degree, for the genuine rank-one quadratic sign sheaf. -/
def adicSignRetract : Retract ((H).obj (signSheaf u et (Integral k))) ((H).obj (permutationSheaf u et (Integral k))) where
  i := (H).map (inclusion u et (Integral k))
  r := (2 : Coeff)⁻¹ • (H).map (transfer u et (Integral k))
  retract := by
    rw [Linear.comp_smul, ← (H).map_comp, inclusion_transfer, (H).map_add, (H).map_id, ← two_smul Coeff, smul_smul]
    simp

theorem adicSign_finrank_le [Module.Finite Coeff ((H).obj (permutationSheaf u et (Integral k)))] :
    Module.finrank Coeff ((H).obj (signSheaf u et (Integral k))) ≤
      Module.finrank Coeff ((H).obj (permutationSheaf u et (Integral k))) := by
  let t := adicSignRetract r j u et cut i ι ψ
  exact LinearMap.finrank_le_finrank_of_injective ((ModuleCat.mono_iff_injective t.i).mp inferInstance)

end DimensionGrowth.KummerSign
