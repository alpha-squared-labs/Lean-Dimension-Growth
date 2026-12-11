/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedOrderLocalLine
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiSignedOrderMonodromy
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualCoefficient
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionLisseLevels
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierCharacterSheaf
import TauCeti.CategoryTheory.Sites.LocallyConstant.Tensor

/-! Recognition of the finite signed coefficient after reducing the integral
Kummer line. The comparison uses the tensor of the two stalk actions. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.ArtinSchreier
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EtaleLinearHom EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.SchemeMonodromy KummerSign MonoidalCategory
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sliceDense sliceSheafify sliceLocallyBijective Sheaf.monoidalCategory

variable {A R S : Type} [CommRing A] [Nontrivial A] [CommRing R] [CommRing S]
  (q : R →+* S) (u : A) (hu : IsUnit u) (two : IsUnit (2:A))
  (et : Algebra.Etale A (KummerSign.Cover u))
local notation "V" => Spec (.of A)
local notation "N" => KummerSign.signSheaf u et R
local notation "line" => (extendCoeff (V) q).obj (N)

include hu two in
theorem extendedSign_isLocallyLine :
    (line).IsLocallyConstantIn (V).smallEtaleTopology (fun W ↦ Nonempty (W ≅ ModuleCat.of S S)) := by
  let P (E : ModuleCat.{0} R) := Nonempty (E ≅ ModuleCat.of R R)
  let Q (E : ModuleCat.{0} S) := Nonempty (E ≅ ModuleCat.of S S)
  have loc := KummerSign.signSheaf_isLocallyLine (R:=R) u et hu two
  apply ((line).isLocallyConstantIn_iff Q).mpr
  intro W
  apply (V).smallEtaleTopology.superset_covering _ (((N).isLocallyConstantIn_iff P).mp loc W)
  intro Z g hg
  obtain ⟨E,⟨b⟩,⟨e⟩⟩ := (locallyConstantSieve_arithmetic _ (N) P g).mp hg
  let E₀ := ModuleCat.extendScalars.{0,0,0} q
  let M := ModuleCat.of R R
  let c := extendSheafification (X:=Z.left) q ((Functor.const _).obj M) ≪≫
    (presheafToSheaf Z.left.smallEtaleTopology (ModuleCat.{0} S)).mapIso ((Functor.compConstIso _ E₀).symm.app M)
  exact (locallyConstantSieve_arithmetic _ (line) Q g).mpr ⟨_,⟨Iso.refl _⟩,
    ⟨(extendCoeffPullbackIso Z.hom q).app (N) ≪≫ (extendCoeff Z.left q).mapIso
      (e ≪≫ (constantSheaf _ _).mapIso b) ≪≫ c ≪≫
      (constantSheaf _ _).mapIso (Functor.Monoidal.εIso E₀).symm⟩⟩

variable {L : Type} [Field L] [Fintype L] [Algebra L A] [ConnectedSpace (Spec (.of A))]
  (r : A) (χ : AddChar L S) (x : GeometricPoint (Spec (.of A)))
local notation "addC" x:arg p:arg => artinSchreierCharacter L A r χ x p
local notation "pointLift" x:arg => fibreLift (k:=L) r x

def signedFiniteCharacter : EtaleFundamentalGroup (V) x →* Sˣ :=
  (addC x (pointLift x)) * (Units.map (Int.castRingHom S).toMonoidHom).comp (squareRootSign u hu two x)

theorem signedFiniteCharacter_openKer : IsOpen ((signedFiniteCharacter u hu two r χ x).ker : Set (EtaleFundamentalGroup (V) x)) := by
  let : TopologicalSpace Sˣ := ⊥
  let : DiscreteTopology Sˣ := ⟨rfl⟩
  let : TopologicalSpace (Multiplicative L) := ⊥
  let : DiscreteTopology (Multiplicative L) := ⟨rfl⟩
  have add : Continuous (addC x (pointLift x)) := (continuous_of_discreteTopology
    (f:=fun t : Multiplicative L ↦ χ.toMonoidHom.toHomUnits t⁻¹)).comp
      ((torsorCover L A r).continuous_character x _)
  have sign := etalePermutationSign_continuous x (squareRootEtaleCover u hu two)
    (fun s ↦ Units.map (Int.castRingHom S).toMonoidHom s)
  exact (isOpen_discrete ({1}:Set Sˣ)).preimage (add.mul sign)

private theorem signedFiniteCharacter_path {s : GeometricPoint (V)}
    (t : finiteEtaleFiberFunctor s ≅ finiteEtaleFiberFunctor x) (σ : EtaleFundamentalGroup _ s) :
    signedFiniteCharacter u hu two r χ x (etaleFundamentalGroupMulEquiv t σ) = signedFiniteCharacter u hu two r χ s σ := by
  change (addC x (pointLift x)) _ * Units.map _ (etalePermutationSign x _ _) =
    (addC s (pointLift s)) _ * Units.map _ (etalePermutationSign s _ _)
  rw [etalePermutationSign_path]
  congr 1
  apply Units.ext
  simp only [artinSchreierCharacter_apply]
  rw [(torsorCover L A r).character_etaleFundamentalGroupMulEquiv t (pointLift s) (pointLift x) σ]

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] (f : A →+* Ω)
local notation "s" => basePoint f
local notation "Φ" => Scheme.pointSmallEtale (s).hom
local notation "F" => ArtinSchreierTwist.characterSheaf r (finiteEtale_fibre L A r).1 χ

theorem extendedSign_pointAction (a : GeometricPoint.Hom (s) (s)) (σ : EtaleFundamentalGroup _ (s))
    (ha : σ.asIso.hom = finiteEtaleFiberMap a) :
    (smallEtalePointHom _ a).sheafFiber.app (line) = ((squareRootSign u hu two (s) σ : ℤ) : S) • 𝟙 _ := by
  let e := extendScalarsStalk q (N) (Φ)
  apply (cancel_mono e.hom).mp
  rw [extendScalarsStalk_pointMap, squareRootSign_pointAction u hu two et f a σ ha]
  rcases Int.units_eq_one_or (squareRootSign u hu two (s) σ) with pos | neg
  · simp [pos,e]
  · simp [neg,e]

variable [Algebra L Ω] (base : ∀ c : L, f (algebraMap L A c) = algebraMap L Ω c)

include base in
private theorem signedTensor_pointAction (a : GeometricPoint.Hom (s) (s)) (σ : EtaleFundamentalGroup _ (s))
    (ha : σ.asIso.hom = finiteEtaleFiberMap a) :
    (smallEtalePointHom _ a).sheafFiber.app ((F) ⊗ (line)) =
      (signedFiniteCharacter u hu two r χ (s) σ : S) • 𝟙 _ := by
  apply KummerSign.tensorStalk_scalar
  · intro z
    let b := characterStalkEvaluation r (finiteEtale_fibre L A r).1 χ f base
      (rootAtPoint r (finiteEtale_fibre L A r).1 f (siteLiftsEquiv f r (finiteEtale_fibre L A r).1 (pointLift (s))))
    apply b.injective
    rw [b.map_smul]
    exact multiplierFibre_pointAction r _ f base χ (pointLift (s)) (pointLift (s)) a σ ha z
  · intro z
    exact ConcreteCategory.congr_hom (extendedSign_pointAction q u hu two et f a σ ha) z

variable [Finite S] (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of A)))
local instance : HasColimitsOfSize.{0,0} (ModuleCat.{1} S) := hasColimitsOfSizeOfUnivLE _
local instance : HasLimitsOfSize.{0,0} (ModuleCat.{1} S) := hasLimitsOfSizeOfUnivLE _
local instance : HasColimitsOfSize.{0,0} AddCommGrpCat.{1} := hasColimitsOfSizeOfUnivLE _
local instance : PreservesColimitsOfSize.{0,0} (ModuleCat.uliftFunctor.{1,0} S) where
  preservesColimitsOfShape := ModuleCat.uliftFunctor_preservesColimitsOfShape S _
local notation "lift" => sheafCompose (V).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} S)
local notation "M" => characterContinuousModule S (signedFiniteCharacter u hu two r χ x)
  (signedFiniteCharacter_openKer u hu two r χ x)
local notation "lisse" => lisseEtaleSheaf B (B.obj (V) hA) x S

include base in
private theorem signedTensorSheafIso_at (realizes : geometricPointRealizesMonodromy (s)) :
    Nonempty ((lift).obj ((F) ⊗ (line)) ≅ (lisse).obj (M)) := by
  obtain ⟨t⟩ := nonempty_finiteEtaleFiberFunctorIso_of_connectedSpace (V) (s) x
  have loc := Sheaf.IsLocallyConstantIn.tensor (R:=ModuleCat.isFG S)
    (fun (E G : ModuleCat.{0} S) (hE : Module.Finite S E) (hG : Module.Finite S G) ↦ show ModuleCat.isFG S (E ⊗ G) from
      inferInstanceAs (Module.Finite S (TensorProduct S E G)))
    (characterSheaf_isLocallyConstant r (finiteEtale_fibre L A r).1 χ)
    ((extendedSign_isLocallyLine q u hu two et).mono (fun _ ⟨e⟩ ↦ Module.Finite.equiv e.symm.toLinearEquiv))
  let T := (F) ⊗ (line)
  let u' := ((Φ).sheafFiberCompIso (ModuleCat.uliftFunctor.{1,0} S)).app T
  let b := multiplierFibre_characterEquiv r (finiteEtale_fibre L A r).1 f base χ (pointLift (s))
  let t₁ := (extendScalarsStalk q (N) (Φ)) ≪≫ (ModuleCat.extendScalars.{0,0,0} q).mapIso
    (KummerSign.stalkLine u et f R hu two).toModuleIso ≪≫ (Functor.Monoidal.εIso (ModuleCat.extendScalars.{0,0,0} q)).symm
  let basis := (Functor.Monoidal.μIso ((Φ).sheafFiber (A:=ModuleCat.{0} S)) (F) (line)).symm ≪≫
    (Iso.refl _ ⊗ᵢ t₁) ≪≫ ρ_ _
  let c := u'.toLinearEquiv.trans (ULift.moduleEquiv.trans (basis.toLinearEquiv.trans b))
  apply lisseCharacterIso_of_stalk B (B.obj (V) hA) x (s) t _ (Deligne.liftedModule_finiteTypeLocallyConstant _ S T loc)
    c _ _ realizes
  intro a σ ha z
  rw [signedFiniteCharacter_path u hu two r χ x t σ]
  apply u'.toLinearEquiv.injective
  have eq := ConcreteCategory.congr_hom (liftedFibre_pointMap (s) a T) z
  change u'.hom _ = (ModuleCat.uliftFunctor.{1,0} S).map ((smallEtalePointHom _ a).sheafFiber.app T) (u'.hom z) at eq
  rw [u'.toLinearEquiv.map_smul]
  exact eq.trans (ULift.ext (ConcreteCategory.congr_hom (signedTensor_pointAction q u hu two et r χ f base a σ ha) _))

/-- At every finite coefficient precision the original tensor carrying the
reduced integral sign is the lisse module with the product character. -/
theorem signedTensorSheafIso [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))] :
    Nonempty ((lift).obj ((F) ⊗ (line)) ≅ (lisse).obj (M)) := by
  let K := (V).residueField (genericPoint (V))
  let Ω := AlgebraicClosure K
  let y := (algebraicClosureGeometricPoint K Ω).map ((V).fromSpecResidueField (genericPoint (V)))
  let g : A →+* Ω := (Spec.preimage y.hom).hom
  let : Algebra L Ω := (g.comp (algebraMap L A)).toAlgebra
  have eq : basePoint g = y := by
    have h : Spec.map (CommRingCat.ofHom g) = y.hom := Spec.map_preimage y.hom
    change (⟨Ω, Spec.map (CommRingCat.ofHom g)⟩ : GeometricPoint (V)) = y
    rw [h]
    rfl
  have realizes : geometricPointRealizesMonodromy (basePoint g) := by
    rw [eq]
    exact genericPoint_realizesMonodromy (V) (SeparableClosure K) Ω
  exact signedTensorSheafIso_at q u hu two et r χ x g (fun _ ↦ rfl) B hA realizes

end DimensionGrowth.BettiPhaseGraph
