/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleBaseChangedFrobenius
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleExtRestriction

/-! The canonical Stacks restriction on module Ext and the project
restriction of abelian cohomology agree under the comparison of coefficients.
On a geometric fibre this compares the full relative Frobenius with the
inverse power automorphism on constants. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections
namespace DimensionGrowth.EtaleSiteComparison
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] {X Y : Scheme.{0}}
local notation "M" => ModuleCat.{1} R
local notation "A" => AddCommGrpCat.{1}
local notation "D" => forget₂ (M) (A)
local notation "U" S:arg => sheafCompose (Scheme.smallEtaleTopology S) (D)
local notation "Z₁" => AddCommGrpCat.of (ULift.{1} ℤ)
local notation "K" S:arg => constantModuleSheaf R (Scheme.smallEtaleTopology S)

local instance : HasLimitsOfSize.{1,1} (ModuleCat.{1} R) :=
  ModuleCat.hasLimitsOfSize.{1,1,1,0}
local instance (S : Scheme.{0}) : HasSheafify S.smallEtaleTopology A :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance (S : Scheme.{0}) : HasExt.{1} (Sheaf S.smallEtaleTopology A) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} S.smallEtaleTopology A
  have := Sheaf.enoughInjectives_of_small.{1,1,0,1,2} S.smallEtaleTopology A
  exact hasExt_of_enoughInjectives.{1} _
local instance (S : Scheme.{0}) : HasExt.{1} (Sheaf S.smallEtaleTopology M) := by
  have := Sheaf.locallySmall_of_small.{1,1,0,1,2} S.smallEtaleTopology M
  have := etaleModules_enoughInjectives.{0,0} R S
  exact hasExt_of_enoughInjectives.{1} _

variable (g : X ⟶ Y) (a : X ≅ Y) (e : smallEtaleBaseChange g ≅ etaleBaseChange a.hom)
local notation "PM" => isoRestriction a (M)
local notation "PA" => isoRestriction a (A)
local notation "cM" => isoRestrictionConstant a (M) (ModuleCat.of R (ULift.{1} R))
local notation "cA" => isoRestrictionConstant a (A) Z₁

/-- An inverse image whose base-change functor on the étale site is
given by an isomorphism of schemes acts by restriction of module sheaves. -/
def moduleRestrictionIso : etaleModuleInverseImage.{0,0} R g ≅ PM :=
  (etaleModuleInverseImageAdj.{0,0} R g).leftAdjointUniq
    ((restrictionSiteAdjunction g a e).sheafPushforwardContinuous (E := M) X.smallEtaleTopology Y.smallEtaleTopology)

/-- The transpose of the restriction comparison is the unit induced by
the counit on étale neighbourhoods. -/
theorem moduleRestrictionIso_transpose (F : Sheaf Y.smallEtaleTopology (M)) :
    (etaleModuleInverseImageAdj.{0,0} R g).homEquiv _ _ ((moduleRestrictionIso R g a e).hom.app F) =
      ((restrictionSiteAdjunction g a e).sheafPushforwardContinuous (E := M)
        X.smallEtaleTopology Y.smallEtaleTopology).unit.app F :=
  Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ _

theorem moduleRestrictionIso_constant (N : M) :
    ((etaleModuleInverseImageConstantIso.{0,0} R g).app N).inv ≫
      (moduleRestrictionIso R g a e).hom.app ((constantSheaf Y.smallEtaleTopology M).obj N) =
      isoRestrictionConstant a M N :=
  restrictionLeftAdjoint_constant g a e M (etaleModuleInverseImageAdj.{0,0} R g)
    (MorphismProperty.Over.mkIdTerminal _ _) N

private theorem forget_restriction {F : Sheaf Y.smallEtaleTopology M} {n : ℕ} (z : Ext.{1} (K Y) F n) :
    ((fourierStacksUnderlyingExtIso X R n).hom.app ((PM).obj F))
      ((Ext.mk₀ (cM)).comp (z.mapExactFunctor (PM)) (zero_add n)) =
    Sheaf.H.pullback (PA) (cA) ((U Y).obj F) n ((fourierStacksUnderlyingExtIso Y R n).hom.app F z) := by
  rw [fourierStacksUnderlyingExtIso_apply, fourierStacksUnderlyingExtIso_apply, Sheaf.H.pullback_apply]
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀, ← Ext.comp_mapExactFunctor]
  rw [moduleConstantGenerator_restriction R a]
  rfl

attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits

/-- After identifying the inverse-image coefficient sheaf, the map from the
Stacks module Ext restriction is ordinary pullback of the underlying cohomology class. -/
theorem moduleExtRestriction_eq_isoPullback {F : Sheaf Y.smallEtaleTopology M} {n : ℕ}
    (z : Ext.{1} (K Y) F n) :
    ((fourierStacksUnderlyingExtIso X R n).hom.app ((PM).obj F))
      ((extFunctorObj (K X) n).map ((moduleRestrictionIso R g a e).hom.app F)
        (etaleModuleExtRestriction R g F n z)) =
      Sheaf.H.pullback (PA) (cA) ((U Y).obj F) n ((fourierStacksUnderlyingExtIso Y R n).hom.app F z) := by
  rw [← forget_restriction R a z]
  apply congrArg
  change (etaleModuleExtRestriction R g F n z).comp (Ext.mk₀ _) (add_zero n) = _
  rw [etaleModuleExtRestriction_apply, Ext.comp_assoc_of_third_deg_zero,
    Ext.mapExactFunctor_comp_mk₀_natTransApp z (moduleRestrictionIso R g a e).hom,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  exact congrArg (fun u : (K X) ⟶ (PM).obj (K Y) ↦
    (Ext.mk₀ u).comp (z.mapExactFunctor (PM)) (zero_add n))
    (moduleRestrictionIso_constant R g a e (ModuleCat.of R (ULift.{1} R)))

section Geometric
variable {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω]
  {T S : Scheme.{0}} {f : S ⟶ Spec (.of k)} {π : T ⟶ S} {b : T ⟶ Spec (.of Ω)}
  (sq : IsPullback π b f (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
  (p l : ℕ) [Fact p.Prime] [CharP k p] [CharP Ω p] (hcard : Fintype.card k = p ^ l)
  (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ x : Ω, σ x = x ^ Fintype.card k)
local notation "φ" => baseChangedGeometricFrobenius sq p l hcard
local notation "δ" => baseChangedConstantIso sq σ.symm
local notation "β" => moduleRestrictionIso R (φ) (δ) (baseChangedGeometricFrobeniusSiteIso sq p l hcard σ hσ)

/-- For a coefficient sheaf on the geometric fibre with descent along the
inverse power automorphism, the full geometric Frobenius on module Ext
followed by descent induces the same operator as pullback and descent on
the underlying étale cohomology. -/
theorem moduleExtGeometricFrobenius {F : Sheaf T.smallEtaleTopology M}
    (d : (isoRestriction (δ) M).obj F ⟶ F) {n : ℕ} (z : Ext.{1} (K T) F n) :
    ((fourierStacksUnderlyingExtIso T R n).hom.app F)
      ((extFunctorObj (K T) n).map ((β).hom.app F ≫ d) (etaleModuleExtRestriction R (φ) F n z)) =
    Sheaf.H.map ((U T).map d) n
      (Sheaf.H.pullback (isoRestriction (δ) A) (isoRestrictionConstant (δ) A Z₁) ((U T).obj F) n
        ((fourierStacksUnderlyingExtIso T R n).hom.app F z)) := by
  rw [Functor.map_comp]
  have nat := DFunLike.congr_fun (congrArg (fun h ↦ h.hom)
    ((fourierStacksUnderlyingExtIso T R n).hom.naturality d))
    ((extFunctorObj (K T) n).map ((β).hom.app F) (etaleModuleExtRestriction R (φ) F n z))
  exact nat.trans (congrArg (Sheaf.H.map ((U T).map d) n)
    (moduleExtRestriction_eq_isoPullback R (φ) (δ) _ z))

end Geometric
end DimensionGrowth.EtaleSiteComparison
