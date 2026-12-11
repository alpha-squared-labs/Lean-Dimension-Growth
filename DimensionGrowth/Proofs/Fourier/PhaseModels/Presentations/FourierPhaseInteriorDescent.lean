/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityOverlapDeck
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierInfinityInteriorDeck
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseDerivedDeck
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseBoundaryLift
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseKernelProjector

/-! The nonzero frequency boundary test for the original Artin–Schreier
phase reduces to intertwining translations on the affine interior. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open ArtinSchreierTwist EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
section Overlap
variable {A : Type} [CommRing A] [Nontrivial A] (p e : ℕ) [Fact p.Prime] [CharP A p]
    (k : Type) [Field k] [Fintype k] [Algebra k A] (card : Fintype.card k = p^e) (ξ y : Aˣ)
local notation "r₀" => ((ξ⁻¹*y : Aˣ):A)
local notation "W₀" => siteObject k (r₀) (finiteEtale_fibre k A (r₀)).1
local notation "overlap" => infinityInteriorCoverIso k ξ y
local notation "E₀" => Scheme.Spec.mapIso (overlap).toRingEquiv.toCommRingCatIso.op
local notation "T₀" => AdjoinRoot (infinityFinitePolynomial (Fintype.card k) (ξ:A) y)

/-- On the overlap the actual phase cover and the reciprocal finite cover
have the same map to the affine base. -/
theorem phaseOverlap_over : (E₀).hom ≫ Spec.algebraMap A (T₀) = (W₀).hom := by
  change Spec.map (CommRingCat.ofHom (overlap).toRingEquiv.toRingHom) ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg (fun f : A →+* Cover k (r₀) => Spec.map (CommRingCat.ofHom f))
  exact RingHom.ext (overlap).commutes

/-- The inverse translation in the actual phase projector is the
negative additive translation of the reciprocal cover on the overlap. -/
theorem phaseOverlap_inverseDeck (a : k) :
    (coverDeckSchemeIso (W₀) (siteDeckIso (r₀) (finiteEtale_fibre k A (r₀)).1 a).symm).hom ≫ (E₀).hom =
      (E₀).hom ≫ (Scheme.Spec.mapIso (infinityFieldDeck p e y k card (-a) (ξ:A)).toRingEquiv.toCommRingCatIso.op).hom := by
  change Spec.map (CommRingCat.ofHom (deck k (r₀) (-a)).val) ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp,← Spec.map_comp]
  exact congrArg (fun f : (T₀) →+* Cover k (r₀) => Spec.map (CommRingCat.ofHom f))
    (infinityInteriorCoverIso_deck p e y k card (-a) ξ).symm
end Overlap

variable {k W : Type} [Field k] [Fintype k] [CommRing W] [Nontrivial W] [Algebra k W] (r : W)
    (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "Y₀" => Spec (.of W)
local notation "V" => siteObject k r (finiteEtale_fibre k W r).1
local notation "g" => (V).hom
local notation "sh" S:arg => EtaleModules.{0,0} Λ S
local notation "pf" f:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f
local notation "pb" f:arg => etaleModuleDerivedInverseImageGeneral.{0,0} Λ f
local notation "s" S:arg => DerivedCategory.singleFunctor (sh S) 0
local notation "L" S:arg => sheafCompose (Scheme.smallEtaleTopology S) (ModuleCat.uliftFunctor.{1,0} Λ)
local notation "C₀" => (constantSheaf (V).left.smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ)
local notation "unit₀" => (L (V).left).obj (C₀)
local notation "D" => (EtaleCompactSections.etaleModuleDirectImage (g) Λ).obj (C₀)
local notation "T" S:arg => etaleDerivedTensor.{0,0} Λ S

/-- The actual finite projection isomorphism followed by removal of the
upstairs unit and the given identification of the pulled-back inputs. -/
def phaseInteriorInputIso (K₀ : DerivedCategory (sh (Y₀))) {U : Scheme.{0}} (v : (V).left ⟶ U)
    (K : DerivedCategory (sh U)) (α : (pb (g)).obj K₀ ≅ (pb v).obj K) :
    ((T (Y₀)).flip.obj K₀).obj ((s (Y₀)).obj ((L (Y₀)).obj (D))) ≅ (pf (g)).obj ((pb v).obj K) := by
  have := phaseDerivedCoverFinite (k := k) r
  exact finiteDirectImageTensorIso Λ (g) (isAddTorsion_of_finite) (unit₀) K₀ ≪≫
    (pf (g)).mapIso ((liftedPhaseUnitTensorIso Λ (V).left).app ((pb (g)).obj K₀)) ≪≫ (pf (g)).mapIso α

variable [IsIntegral (Spec (.of W))] [IsNormal (Spec (.of W))]
    {A : Type} [CommRing A] [IsDomain A] (p e : ℕ) [Fact p.Prime] [CharP A p] (hq : 2 ≤ p^e) (ξ : A)
local notation "R" => InfinityFrequencyRing A
local notation "S" => Spec (.of (R))
variable (N : ℕ) (pos : 0 < N) (invertible : IsUnit (N : A)) (van : (N : Λ) = 0)
    {U : Scheme.{0}} (j : U ⟶ Spec (.of A)) [QuasiCompact j] [QuasiSeparated j]
    (i : (siteObject k r (finiteEtale_fibre k W r).1).left ⟶ Spec (.of (InfinityVariableFiniteRing (p^e) ξ)))
    (v : (siteObject k r (finiteEtale_fibre k W r).1).left ⟶ U)
    (sq : IsPullback i v (Spec.algebraMap A (InfinityVariableFiniteRing (p^e) ξ)) j)
    (j₀ : Spec (.of W) ⟶ Spec (.of (InfinityFrequencyRing A))) [IsOpenImmersion j₀]
    (w : (siteObject k r (finiteEtale_fibre k W r).1).hom ≫ j₀ = i ≫ Spec.algebraMap (InfinityFrequencyRing A) (InfinityVariableFiniteRing (p^e) ξ))
    (K : DerivedCategory (EtaleModules.{0,0} Λ U)) (l : ℤ) (lo : K.IsGE l)
    (K₀ : DerivedCategory (EtaleModules.{0,0} Λ (Spec (.of W))))
    (α : (etaleModuleDerivedInverseImageGeneral.{0,0} Λ (siteObject k r (finiteEtale_fibre k W r).1).hom).obj K₀ ≅ (etaleModuleDerivedInverseImageGeneral.{0,0} Λ v).obj K)
    (c : k → A) (hc : ∀ a : k, (c a)^(p^e) = c a)
    (hg : ∀ a : k, (cartesianDeckIso sq (infinityVariableDeck p e hq ξ (c a) (hc a))
      (infinityVariableDeck_over p e hq ξ (c a) (hc a))).hom ≫ (siteObject k r (finiteEtale_fibre k W r).1).hom = (siteObject k r (finiteEtale_fibre k W r).1).hom)
local notation "cmp" => phaseInteriorInputIso r Λ K₀ v K α
local notation "tensor" => (s (Y₀)) ⋙ (T (Y₀)).flip.obj K₀
local notation "interior" a:arg => infinityInteriorFiniteDeck p e hq ξ Λ j i v sq K (c a) (hc a) (g) (hg a)
variable (ψ : AddChar k Λ) (unit : IsUnit (Fintype.card k : Λ)) (hψ : ∑ a : k, ψ a = 0)
    (site : BigEtaleSite.{0}) (hW : schemeSizeBelow site.cutoff (Spec (CommRingCat.of W))) (x : GeometricPoint (Spec (CommRingCat.of W)))
    (o : (finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover k W r))
    (z : GeometricPoint (Spec (CommRingCat.of (InfinityFrequencyRing A)))) (zero : (Spec.preimage z.hom).hom (algebraMap A (InfinityFrequencyRing A) ξ) = 0) (n : ℤ)
local notation "phase" => Stacks.ArtinSchreier.artinSchreierLevelSheaf k W r Λ ψ site hW x o

include pos invertible van lo zero w unit hψ in
/-- Under the interior equivariance of the finite projection on the
original phase, its compactified boundary stalk vanishes in every degree.
All comparisons after the interior tensor product are supplied by Leray. -/
theorem phaseBoundary_zero_of_interiorIntertwining
    (eq : letI := phaseDerivedCoverFinite (k := k) r
      ∀ a : k, (tensor).map ((L (Y₀)).map (phaseInverseDeck r Λ a)) ≫ (cmp).hom =
        (cmp).hom ≫ (interior a)) :
    IsZero ((Scheme.pointSmallEtale z.hom).sheafFiber.obj ((DerivedCategory.homologyFunctor (sh (S)) n).obj
      ((pf j₀).obj (((T (Y₀)).obj ((s (Y₀)).obj (phase))).obj K₀)))) := by
  have := phaseDerivedCoverFinite (k := k) r
  apply phaseBoundaryStalk_zero_of_fixed r Λ ψ unit hψ site hW x o j₀ K₀ z n
  intro a
  let H := (pf j₀) ⋙ DerivedCategory.homologyFunctor (sh (S)) n ⋙
    (Scheme.pointSmallEtale z.hom).sheafFiber (A := ModuleCat.{1} Λ)
  let orig := (tensor).map ((L (Y₀)).map (phaseInverseDeck r Λ a))
  let cov := interior a
  have h : orig ≫ (cmp).hom = (cmp).hom ≫ cov := eq a
  have fixed : H.map cov = 𝟙 _ := infinityInteriorFiniteDeck_stalk p e hq ξ Λ N pos invertible van j i v sq K l lo n
    (c a) (hc a) z zero (g) j₀ w (hg a)
  unfold phaseBoundaryStalk
  change H.map orig = 𝟙 _
  apply (cancel_mono (H.mapIso (cmp)).hom).mp
  change H.map orig ≫ H.map (cmp).hom = 𝟙 _ ≫ H.map (cmp).hom
  rw [← H.map_comp,h,H.map_comp,fixed]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end DimensionGrowth.Fourier
