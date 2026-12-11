/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzPencilTwistedStalk
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneSmallLisseLevels
import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCompactDegreeZero
import TauCeti.CategoryTheory.Sites.LocallyConstant.Tensor

/-! Extension of finite local models and tensoring with the actual
rank-one character preserve finite local constancy on the chosen open. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.OplaxMonoidal Opposite
namespace DimensionGrowth.Katz
open EtaleCompactSections EtaleLinearHom EtaleSpecialization
attribute [local instance] Sheaf.monoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {Y U : Scheme.{0}} {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
local notation "M" => ModuleCat.{0} R
local notation "N" => ModuleCat.{0} S
local notation "E" => ModuleCat.extendScalars.{0,0,0} (algebraMap R S)
local notation "extS" Z:arg => Sheaf.composeAndSheafify (Scheme.smallEtaleTopology Z) (E)

private def extendScalars_inverseImage (f : U ⟶ Y) (F : ModSheaf Y R) :
    (arithmeticPullback f (N)).obj ((extS Y).obj F) ≅
      (extS U).obj ((arithmeticPullback f (M)).obj F) :=
  ((etaleBaseChange f).composeAndSheafifyCompSheafPullbackIso
    (ModuleCat.extendRestrictScalarsAdj.{0,0,0} (algebraMap R S))).app F

/-- Extending scalars takes finite étale local module presentations to finite
local presentations, even when the coefficient extension is not flat. -/
theorem extendScalars_finiteLisse (F : ModSheaf U R)
    (h : F.IsLocallyConstantIn U.smallEtaleTopology (ModuleCat.isFG R)) :
    ((extS U).obj F).IsLocallyConstantIn U.smallEtaleTopology (ModuleCat.isFG S) := by
  apply (((extS U).obj F).isLocallyConstantIn_iff _).mpr
  intro W
  apply U.smallEtaleTopology.superset_covering _ ((F.isLocallyConstantIn_iff _).mp h W)
  intro V f hg
  obtain ⟨A,finite,⟨e⟩⟩ := (locallyConstantSieve_arithmetic (M) F _ f).mp hg
  have : Module.Finite R A := finite
  have fg : Module.Finite S ((E).obj A) :=
    Module.Finite.equiv (extendScalarsTensor R S A).symm
  refine (locallyConstantSieve_arithmetic (N) _ _ f).mpr ⟨_,fg,⟨?_⟩⟩
  exact extendScalars_inverseImage V.hom F ≪≫
    (extS V.left).mapIso e ≪≫ (Sheaf.constantSheafCompComposeAndSheafifyIso V.left.smallEtaleTopology (E)).app A

private theorem tensorFiniteLisse (F G : ModSheaf U S)
    (hf : F.IsLocallyConstantIn U.smallEtaleTopology (ModuleCat.isFG S))
    (hg : G.IsLocallyConstantIn U.smallEtaleTopology (ModuleCat.isFG S)) :
    (F ⊗ G).IsLocallyConstantIn U.smallEtaleTopology (ModuleCat.isFG S) := by
  let P := ModuleCat.isFG S
  apply ((F ⊗ G).isLocallyConstantIn_iff P).mpr
  intro W
  apply U.smallEtaleTopology.superset_covering _ (U.smallEtaleTopology.intersection_covering
    ((F.isLocallyConstantIn_iff P).mp hf W) ((G.isLocallyConstantIn_iff P).mp hg W))
  intro V f ⟨a,b⟩
  obtain ⟨A,fa,⟨ea⟩⟩ := (locallyConstantSieve_arithmetic (N) F P f).mp a
  obtain ⟨B,fb,⟨eb⟩⟩ := (locallyConstantSieve_arithmetic (N) G P f).mp b
  have : Module.Finite S A := fa
  have : Module.Finite S B := fb
  have : IsIso (δ (arithmeticPullback V.hom (N)) F G) := pullbackTensor_isIso V.hom F G
  apply (locallyConstantSieve_arithmetic (N) _ P f).mpr
  exact ⟨A ⊗ B,inferInstanceAs (Module.Finite S (TensorProduct S A B)),⟨asIso (δ _ F G) ≪≫
    (ea ⊗ᵢ eb) ≪≫ constantSheafTensorIso V.left.smallEtaleTopology A B⟩⟩

namespace ProjectivePencil
open DimensionGrowth.Fourier
variable {k : Type} [Field k] [Fintype k] {n r : ℕ} (P : ProjectivePencil k n r) (i : ℕ)
    (S : Type) [Field S] [CharP S 2] (h : U ⟶ Spec (.of (Polynomial k)))
local instance : Algebra ℤ_[2] S :=
  ((ZMod.castHom (by decide : 2 ∣ 2) S).comp (PadicInt.toZMod (p := 2))).toAlgebra
local notation "T" m:arg => (directImageTower 2 P.projection i).obj (op m)
local notation "D" => Sheaf.composeAndSheafify (Spec (.of (Polynomial k))).smallEtaleTopology
  (ModuleCat.extendScalars.{0,0,0} (algebraMap ℤ_[2] S))
local notation "X" => (Polynomial.X : Polynomial k)
local notation "et" => (ArtinSchreierTwist.finiteEtale_fibre k (Polynomial k) (X)).1

/-- Lissity of the original integral module suffices on this same open
for the coefficient sheaf that occurs in the compact-group calculation. -/
theorem residualTwistedSheaf_finiteLisse {level : ℕ} (ψ : AddChar k S)
    (lc : ((arithmeticPullback h (ModuleCat.{0} ℤ_[2])).obj (T level)).IsLocallyConstantIn
      U.smallEtaleTopology (ModuleCat.isFG ℤ_[2])) :
    ftlcProperty U S (liftedResidualSystem
      ((arithmeticPullback h (ModuleCat.{0} S)).obj (P.residualTwistedSheaf i S ψ level))) := by
  let C := ArtinSchreierTwist.characterSheaf (X) (et) ψ
  let H := arithmeticPullback h (ModuleCat.{0} S)
  let c := extendScalars_inverseImage (S := S) h (T level)
  have hD := (extendScalars_finiteLisse (S := S) _ lc).of_iso c.symm
  have hC := arithmeticPullback_locallyConstant (ModuleCat.{0} S) h C
    (ArtinSchreierTwist.characterSheaf_isLocallyLine (X) (et) ψ)
  have fg (V : ModuleCat.{0} S) (e : Nonempty (V ≅ ModuleCat.of S S)) : ModuleCat.isFG S V :=
    Module.Finite.equiv e.some.toLinearEquiv.symm
  have lcC := hC.mono fg
  have tensor := tensorFiniteLisse _ _ hD lcC
  have := pullbackTensor_isIso h ((D).obj (T level)) C
  exact Deligne.liftedModule_finiteTypeLocallyConstant U S _ (tensor.of_iso (asIso (δ H ((D).obj (T level)) C)).symm)

end ProjectivePencil
end DimensionGrowth.Katz
