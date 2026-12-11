/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhasePunctureDeck
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseKernelProjector

/-! Boundary criterion for the actual Fourier input on the punctured nonzero-frequency chart. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open ArtinSchreierTwist EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type} [CommRing A] (ξ : A)
local notation "R" => InfinityFrequencyRing A
local notation "r₀" => algebraMap A (R) ξ
local notation "W" => Localization.Away (r₀)
local notation "U" => Localization.Away ξ
local notation "y" => infinityOrdinaryFrequency A
local notation "x" => (IsLocalization.Away.algebraMap_isUnit (S := (W)) (r₀)).unit
local notation "hx" => (IsLocalization.Away.algebraMap_isUnit (S := (W)) (r₀)).unit_spec.symm
local notation "yW" => Units.map (algebraMap (R) (W)).toMonoidHom (y)
local notation "r" => ((x⁻¹ * (yW) : (W)ˣ):(W))
local notation "j" => Spec.algebraMap A (U)
local notation "j₀" => Spec.algebraMap (R) (W)

variable (k : Type) [Field k] [Fintype k] [Algebra k A] [Nontrivial (Localization.Away (algebraMap A (InfinityFrequencyRing A) ξ))]
variable (p e : ℕ) (size : Fintype.card k = p^e)
local notation "T" => InfinityVariableFiniteRing (p^e) ξ
local notation "C" => siteObject k (r) (finiteEtale_fibre k (W) (r)).1
local notation "g" => (C).hom
local notation "h" => phasePunctureProjection ξ
local notation "v" => (g) ≫ (h)
variable [IsDomain A] [Fact p.Prime] [CharP A p] (two : 2 ≤ p^e) (Λ : Type) [CommRing Λ]
local notation "pb" f:arg => etaleModuleDerivedInverseImageGeneral.{0,0} Λ f
local notation "pf" f:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ f
variable (K : DerivedCategory (EtaleModules.{0,0} Λ (Spec (CommRingCat.of (Localization.Away ξ)))))
variable (N : ℕ) (pos : 0 < N) (unit : IsUnit (N : A)) (van : (N : Λ) = 0)
    (l : ℤ) (lo : K.IsGE l) (z : GeometricPoint (Spec (CommRingCat.of (InfinityFrequencyRing A))))
    (zero : (Spec.preimage z.hom).hom (algebraMap A (InfinityFrequencyRing A) ξ) = 0) (n : ℤ)
local notation "pt" => (Scheme.pointSmallEtale z.hom).sheafFiber (A := ModuleCat.{1} Λ)
local notation "H" => DerivedCategory.homologyFunctor (EtaleModules.{0,0} Λ (Spec (.of (R)))) n

section Phase
variable [Finite Λ] [IsIntegral (Spec (CommRingCat.of (Localization.Away (algebraMap A (InfinityFrequencyRing A) ξ))))]
    [IsNormal (Spec (CommRingCat.of (Localization.Away (algebraMap A (InfinityFrequencyRing A) ξ))))]
local notation "K₀" K':arg => (pb (h)).obj K'
local notation "α" K':arg => ((etaleModuleDerivedInverseImageCompIsoUnconditional.{0,0} Λ (g) (h)).app K').symm
local notation "P₀" K':arg => phaseInteriorInputIso (r) Λ (K₀ K') (v) K' (α K')
local notation "L" => sheafCompose (Scheme.smallEtaleTopology (Spec (.of (W)))) (ModuleCat.uliftFunctor.{1,0} Λ)
local notation "S₀" => DerivedCategory.singleFunctor (EtaleModules.{0,0} Λ (Spec (.of (W)))) 0
local notation "T₀" => etaleDerivedTensor.{0,0} Λ (Spec (.of (W)))
variable (ψ : AddChar k Λ) (order : IsUnit (Fintype.card k : Λ)) (sum : ∑ a : k, ψ a = 0)
    (site : BigEtaleSite.{0}) (small : schemeSizeBelow site.cutoff (Spec (CommRingCat.of (Localization.Away (algebraMap A (InfinityFrequencyRing A) ξ)))))
    (x₀ : GeometricPoint (Spec (CommRingCat.of (Localization.Away (algebraMap A (InfinityFrequencyRing A) ξ)))))
include size two pos unit van lo zero order sum in
/-- The boundary criterion on the original affine chart, with both pullback
squares, all inverse deck maps, and the comparison on the input determined. -/
theorem phasePuncture_boundary_zero
    (o : (finiteEtaleFiberFunctor x₀).obj (Stacks.ArtinSchreier.cover k (W) (r)))
    (eq : ∀ a : k, ((S₀) ⋙ (T₀).flip.obj (K₀ K)).map ((L).map (phaseInverseDeck (r) Λ a)) ≫ (P₀ K).hom =
      (P₀ K).hom ≫ phasePunctureInverseAction ξ k a Λ K) :
    IsZero ((pt).obj ((H).obj ((pf (j₀)).obj (((T₀).obj ((S₀).obj (Stacks.ArtinSchreier.artinSchreierLevelSheaf k (W) (r) Λ ψ site small x₀ o))).obj (K₀ K))))) := by
  apply phaseBoundaryStalk_zero_of_fixed (r) Λ ψ order sum site small x₀ o (j₀) (K₀ K) z n
  intro a
  let obs := (pf (j₀)) ⋙ (H) ⋙ (pt)
  let orig := ((S₀) ⋙ (T₀).flip.obj (K₀ K)).map ((L).map (phaseInverseDeck (r) Λ a))
  let action := phasePunctureInverseAction ξ k a Λ K
  have fixed : obs.map action = 𝟙 _ := phasePunctureInverseAction_stalk ξ k p e size two a Λ K N pos unit van l lo z zero n
  have move : orig ≫ (P₀ K).hom = (P₀ K).hom ≫ action := eq a
  change obs.map orig = 𝟙 _
  apply (cancel_mono (obs.mapIso (P₀ K)).hom).mp
  change obs.map orig ≫ obs.map (P₀ K).hom = 𝟙 _ ≫ obs.map (P₀ K).hom
  rw [← obs.map_comp,move,obs.map_comp,fixed]
  exact (Category.comp_id _).trans (Category.id_comp _).symm
end Phase
end DimensionGrowth.Fourier
