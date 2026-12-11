/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionTowerLevels
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierKummerLine
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiTensorDiagramPullback
import TauCeti.CategoryTheory.Sites.LocallyConstant.Tensor

/-! The actual finite-level module sheaves on a phase chart are locally
constant, including the sign pulled back from the base chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier EtaleCompactSections EtaleLinearHom ArtinSchreierTwist EndpointOrthogonality
attribute [local instance] sliceDense sliceSheafify sliceLocallyBijective
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] {A : Type} [CommRing A] [Nontrivial A] [Algebra L A] (r : A)
local notation "O" => ↥(characterOrder ι ψ)
local notation "M" => ModuleCat.{0} (O)
local notation "V" => Spec (CommRingCat.of A)
local notation "T" => orderTraceDiagram ι ψ L r
local notation "up" X:arg => sheafCompose (Scheme.smallEtaleTopology X) (ModuleCat.uliftFunctor.{1,0} (O))
local notation "lc" X:arg G:arg => Sheaf.IsLocallyConstantIn (Scheme.smallEtaleTopology X) (fun _ : M ↦ True) G

theorem orderTraceDiagram_locallyConstant (a : ℕ) : lc (V) ((T).obj (op a)) := by
  let q := Ideal.Quotient.mk ((Ideal.span ({(2:O)} : Set (O)))^a)
  let F := characterSheaf r (finiteEtale_fibre L A r).1 (orderTraceCharacterLevel ι ψ L a)
  let P (E : ModuleCat.{0} (characterOrderLevel ι ψ a)) := Nonempty (E ≅ ModuleCat.of _ (characterOrderLevel ι ψ a))
  let P' (_ : M) := True
  have localF : F.IsLocallyConstantIn _ P := characterSheaf_isLocallyLine r _ _
  apply (((T).obj (op a)).isLocallyConstantIn_iff P').mpr
  intro U
  apply (V).smallEtaleTopology.superset_covering _ ((F.isLocallyConstantIn_iff P).mp localF U)
  intro W f member
  obtain ⟨E,_,⟨e⟩⟩ := (locallyConstantSieve_arithmetic _ F P f).mp member
  refine (locallyConstantSieve_arithmetic _ _ P' f).mpr ⟨(ModuleCat.restrictScalars.{0} q).obj E,trivial,⟨?_⟩⟩
  exact (pullbackRestrictCoefficients W.hom q).app F ≪≫ (restrictCoeff W.left q).mapIso e ≪≫
    (constantCommuteCompose W.left.smallEtaleTopology (ModuleCat.restrictScalars.{0} q)).app E

theorem signedOrderTrace_locallyConstant {Y : Scheme.{0}} (p : (V) ⟶ Y)
    (N : ModSheaf Y (O)) (loc : lc Y N) (a : ℕ) :
    ∃ G : ModSheaf (V) (O), (lc (V) G) ∧ Nonempty ((up (V)).obj G ≅
      ((T) ⋙ up (V) ⋙ tensorRight ((etaleModuleInverseImage.{0,0} (O) p).obj ((up Y).obj N))).obj (op a)) := by
  let C := (arithmeticPullback p (M)).obj N
  let G := ((T).obj (op a)) ⊗ C
  have lg : lc (V) G := Sheaf.IsLocallyConstantIn.tensor (fun _ _ _ _ ↦ trivial)
    (orderTraceDiagram_locallyConstant ι ψ L r a) (arithmeticPullback_locallyConstant (M) p N loc)
  let e := (sheafTensorDiagram (T) C).app (op a)
  let h := (liftedModuleInverseImage (O) p).app N
  exact ⟨G,lg,⟨(up (V)).mapIso e.symm ≪≫ (liftedTensorCoefficientRight (O) C).app ((T).obj (op a)) ≪≫
    (Iso.refl _ ⊗ᵢ h.symm)⟩⟩

theorem sectionSign_locallyConstant (K R : Type) [Field K] [IsAlgClosed K] [CommRing R]
    (two : IsUnit (2:K)) {B : Type} [CommRing B] [Nontrivial B] [Algebra K B]
    (u : B) (hu : IsUnit u) (et : Algebra.Etale B (KummerSign.Cover u)) :
    (KummerSign.signSheaf u et R).IsLocallyConstantIn (Spec (.of B)).smallEtaleTopology (fun _ ↦ True) := by
  let W := KummerSign.siteObject u et
  have twoB : IsUnit (2:B) := by simpa only [map_ofNat] using two.map (algebraMap K B)
  let b := (KummerSign.cover_finiteEtale u hu twoB).2.some
  let : Module.Finite B (KummerSign.Cover u) := Module.Finite.of_basis b
  have : Surjective W.hom := ⟨Algebra.IsIntegral.comap_surjective B (KummerSign.Cover u)⟩
  apply locallyConstant_of_etaleCover W.hom
  let e := KummerSign.signSheaf_onCover K two u et R hu ≪≫
    Sheaf.tensorUnitIsoConstantSheaf W.left.smallEtaleTopology (ModuleCat.{0} R)
  exact (Sheaf.isLocallyConstantIn_constantSheaf (P:=fun _ ↦ True) trivial).of_iso e.symm

end DimensionGrowth.BettiPhaseGraph
