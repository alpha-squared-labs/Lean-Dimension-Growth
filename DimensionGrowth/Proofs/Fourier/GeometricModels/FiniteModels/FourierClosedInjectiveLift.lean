/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierPlaneHenselianStalk
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperEquivalence
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ClosedImmersionAffineChartInjective

/-! A two-affine closed immersion and the finite étale lifting input for the plane. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange Stacks.EtaleCohomology Stacks.Cohomology.ZModSheaf
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- Stacks 0A51 for a closed subscheme of a scheme covered by two affine
opens with affine intersection, and injectives among modules of fixed exponent. -/
theorem fourierClosedImmersion_twoAffine_injective {X Z : Scheme.{0}}
    (i : Z ⟶ X) [IsClosedImmersion i] (U V : X.Opens) (cover : U ⊔ V = ⊤)
    (hu : IsAffineOpen U) (hv : IsAffineOpen V) (hw : IsAffineOpen (U ⊓ V))
    (m : ℕ) [NeZero m] (I : SheafOfModules.{1} (zmodRingSheaf.{1} X.smallEtaleTopology m))
    [Injective I] (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (Sheaf.H.{1} ((etaleAbelianInverseImage.{0,0} i).obj ((SheafOfModules.toSheaf _).obj I)) q) := by
  have cov : i ⁻¹ᵁ U ⊔ i ⁻¹ᵁ V = ⊤ := by
    change i ⁻¹ᵁ (U ⊔ V) = _
    rw [cover]; rfl
  apply ConstantTransport.subsingleton_H_of_subsingleton_H_toMayerVietoris
  apply MayerVietoris.subsingleton_H_of_two_opens _ (i ⁻¹ᵁ U) (i ⁻¹ᵁ V) cov _ _ _ q hq
  · exact fun n hn ↦ subsingleton_H'_preimage_of_injective i m I _ hw n hn
  · exact fun n hn ↦ subsingleton_H'_preimage_of_injective i m I _ hu n hn
  · exact fun n hn ↦ subsingleton_H'_preimage_of_injective i m I _ hv n hn

variable (k : Type) [Field k]
local notation "A" => Polynomial k
local notation "g" => (projectiveLine (Polynomial k) ↘ Spec (CommRingCat.of (Polynomial k)))
variable {V : Scheme.{0}} (t : V ⟶ projectiveLine (Polynomial k)) [IsFinite t]
variable (R : Type) [CommRing R] [IsLocalRing R] (b : Spec (.of R) ⟶ Spec (.of (Polynomial k)))
local notation "p" => pullback.fst b (t ≫ (g))
local notation "Y" => pullback b (t ≫ (g))
local notation "w" => pullback.snd b (t ≫ (g)) ≫ t

/-- On a finite model of the glued relative line, restrictions of injectives
to the closed fibre vanish in every degree at least two, for any nonzero
coefficient modulus and any local parameter ring. -/
theorem fourierFiniteProperModel_closedHigher_injective (m : ℕ) [NeZero m]
    (I : SheafOfModules.{1} (zmodRingSheaf.{1} (Y).smallEtaleTopology m)) [Injective I]
    (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (Sheaf.H.{1} ((etaleAbelianInverseImage.{0,0} (closedFibreInclusion R (p))).obj
      ((SheafOfModules.toSheaf _).obj I)) q) := by
  have : IsAffineHom (pullback.snd b (t ≫ (g))) :=
    MorphismProperty.pullback_snd _ _ (isAffineHom_of_isAffine b)
  have : IsClosedImmersion (closedFibreInclusion R (p)) := isClosedImmersion_closedFibreInclusion R (p)
  let U := (w) ⁻¹ᵁ (projectiveLineXChart A).opensRange
  let W := (w) ⁻¹ᵁ (projectiveLineYChart A).opensRange
  have cover : U ⊔ W = ⊤ := by
    change (w) ⁻¹ᵁ ((projectiveLineXChart A).opensRange ⊔ (projectiveLineYChart A).opensRange) = _
    rw [fourierProjectiveLine_chartCover]; rfl
  exact fourierClosedImmersion_twoAffine_injective _ U W cover
    ((isAffineOpen_opensRange (projectiveLineXChart A)).preimage (w))
    ((isAffineOpen_opensRange (projectiveLineYChart A)).preimage (w))
    ((fourierProjectiveLine_chartOverlapAffine k).preimage (w)) m I q hq

/-- For a proper scheme over a henselian local ring, object lifting on
all finite, finitely presented models gives the equivalence on each model.
Full faithfulness follows from the graph argument of Stacks 0GS2. -/
theorem fourierClosedFibre_finiteEtaleEquivalence_of_coverLifting
    (S : Type) [CommRing S] [HenselianLocalRing S] {X : Scheme.{0}} (π : X ⟶ Spec (.of S)) [IsProper π]
    (lifts : ∀ {T : Scheme.{0}} (f : T ⟶ X) [IsFinite f], FinitePresentation f →
      (finiteEtaleBaseChange (pullback.fst f (closedFibreInclusion S π))).EssSurj) :
    ∀ {T : Scheme.{0}} (f : T ⟶ X) [IsFinite f], FinitePresentation f →
      (finiteEtaleBaseChange (pullback.fst f (closedFibreInclusion S π))).IsEquivalence := by
  intro T f _ fp
  let i := closedFibreInclusion S π
  apply isEquivalence_finiteEtaleBaseChange_of_essSurjOver (pullback.fst f i)
  · intro x
    obtain ⟨z,hz⟩ := exists_pullback_fst_mem_of_isClosed i
      (exists_closedFibreInclusion_mem_of_isClosed S π) f (closure {x}) isClosed_closure
      ⟨x, subset_closure (Set.mem_singleton x)⟩
    exact ⟨_, ⟨z,rfl⟩, specializes_iff_mem_closure.mpr hz⟩
  · intro P
    apply finiteEtaleBaseChangeEssSurjOver_of_essSurj
    have : IsFinite P.hom := P.prop.1
    have : Etale P.hom := P.prop.2
    have : LocallyOfFinitePresentation f := fp.1
    rw [← pullbackRightPullbackFstIso_hom_fst f i P.hom]
    exact essSurj_finiteEtaleBaseChange_comp_of_isIso _ _ (lifts (P.hom ≫ f) ⟨inferInstance, inferInstance, inferInstance⟩)

attribute [local instance] geometricGerm_henselian geometricGerm_residue_isSepClosed
variable {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of (Polynomial k)))
local notation "Rₛ" => etaleCartierRingGerm s
local notation "v" => (chartOverCone s).pt.hom
local notation "pₛ" => pullback.fst (v) (t ≫ (g))
local notation "Yₛ" => pullback (v) (t ≫ (g))

/-- Finite étale lifting on the finite covers of a single strict local
model suffices for the remaining degree one (Stacks 0A48 and 0A5G). -/
theorem fourierFiniteProperModel_closedInjectiveLow_of_finiteEtaleLift
    (liftCovers : ∀ {T : Scheme.{0}} (f : T ⟶ (Yₛ)) [IsFinite f] (_ : FinitePresentation f),
      (finiteEtaleBaseChange (pullback.fst f (closedFibreInclusion (Rₛ) (pₛ)))).IsEquivalence) :
    FourierPlaneClosedInjectiveLow k t s := by
  intro I inj q hq
  rcases Finset.mem_insert.mp hq with h | h
  · subst q
    exact subsingleton_H_one_closedFibre_of_injective_of_finiteEtaleLift (Rₛ) (pₛ) (2^1) liftCovers I
  · have q₂ : q = 2 := Finset.mem_singleton.mp h
    subst q
    exact fourierFiniteProperModel_closedHigher_injective k t (Rₛ) (v) (2^1) I 2 (by decide)

/-- Every finite étale cover of the closed fibre of a finite, finitely
presented scheme over this strict local model lifts to that scheme. -/
def FourierFiniteProperModelCoverLifting : Prop :=
  ∀ {T : Scheme.{0}} (f : T ⟶ (Yₛ)) [IsFinite f], FinitePresentation f →
    (finiteEtaleBaseChange (pullback.fst f (closedFibreInclusion (Rₛ) (pₛ)))).EssSurj

/-- Object lifting for finite étale covers on every finite, finitely presented
model suffices. Fullness and faithfulness then follow by lifting graphs and
using that every nonempty closed subset meets the closed fibre. -/
theorem fourierFiniteProperModel_closedInjectiveLow_of_coverLifting
    (liftCovers : FourierFiniteProperModelCoverLifting k t s) :
    FourierPlaneClosedInjectiveLow k t s := by
  apply fourierFiniteProperModel_closedInjectiveLow_of_finiteEtaleLift
  exact fourierClosedFibre_finiteEtaleEquivalence_of_coverLifting (Rₛ) (pₛ) liftCovers

/-- The critical binary bound on the affine plane follows from lifting
finite étale covers at the closed parameters of its finite proper models. -/
theorem fourierAffinePlane_binaryBound_of_closedCoverLifting [IsAlgClosed k] [NeZero (2 : k)]
    (liftCovers : ∀ {W : Scheme.{0}} (u : W ⟶ projectiveLine (Polynomial k)) [IsFinite u] [Surjective u]
      (z : Spec (.of (Polynomial k))), IsClosed ({z} : Set (Spec (.of (Polynomial k)))) →
        FourierFiniteProperModelCoverLifting k u (geometricPoint z)) :
    FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin 2) k))) 2 2 := by
  apply fourierAffinePlane_binaryBound_of_closedFiniteProperInjective
  apply fourierPlane_closedFiniteProperInjective_of_closedInjectiveLow
  intro W u _ _ z hz
  exact fourierFiniteProperModel_closedInjectiveLow_of_coverLifting k u (geometricPoint z) (liftCovers u z hz)

end DimensionGrowth
