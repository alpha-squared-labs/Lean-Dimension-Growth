/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactStar
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportFunctoriality.BoundedBelowToDirectImage
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleOpenClosedTriangle

/-! The comparison of compact and ordinary integrals across the boundary of
a compactification. Laumon, §1.3.1, p. 146, uses vanishing at infinity to
obtain the comparison for the Fourier kernel. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (Λ : Type) [CommRing Λ] {U X Z : Scheme.{0}}
local notation "D" f => etaleModuleDerivedInverseImagePlus.{0,0} Λ f
local notation "R" f => etaleModuleDerivedDirectImage.{0,0} Λ f
local notation "H" q => DerivedCategory.Plus.homologyFunctor _ q

/-- The canonical comparison for an open immersion is invertible after
restriction back to the open, even for an arbitrary bounded-below complex. -/
theorem openComparison_restrict (j : U ⟶ X) [IsOpenImmersion j]
    (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ U)) :
    IsIso ((D j).map ((etaleModuleDerivedExtensionByZeroToDirectImagePlus.{0,0} Λ j).app K)) := by
  let F := etaleModuleExtensionByZero.{0,0} Λ j
  let G := etaleModuleDirectImage.{0,0} Λ j
  let T := etaleModuleRestriction.{0,0} Λ j
  let u := etaleModuleExtensionByZeroToDirectImage.{0,0} Λ j
  let v := Functor.whiskerRight u T
  have : IsIso v := (NatTrans.isIso_iff_isIso_app _).2 (fun M =>
    isIso_etaleModuleRestriction_map_extensionByZeroToDirectImage Λ j M)
  have : IsIso (Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans v) := by
    rw [← show (asIso v).hom = v from rfl,
      ← Stacks.DerivedIndexing.rightDerivedFunctorPlusNatIso_hom_eq]
    infer_instance
  have : IsIso (Functor.rightDerivedFunctorPlusComp F T) :=
    Functor.isIso_rightDerivedFunctorPlusComp_of_rightAcyclic _ _ fun M _ => T.rightAcyclic_of_exact _
  have : IsIso (Functor.rightDerivedFunctorPlusComp G T) :=
    Functor.isIso_rightDerivedFunctorPlusComp_of_rightAcyclic _ _ fun M _ => T.rightAcyclic_of_exact _
  let f := (etaleModuleDerivedExtensionByZeroToDirectImagePlus.{0,0} Λ j).app K
  have w := NatTrans.congr_app (Stacks.DerivedIndexing.rightDerivedFunctorPlusComp_natTrans_whiskerRight u T) K
  have : IsIso ((Functor.rightDerivedFunctorPlusComp F T).app K ≫ T.rightDerivedFunctorPlus.map f) := by
    rw [← show _ = (Functor.rightDerivedFunctorPlusComp F T).app K ≫ T.rightDerivedFunctorPlus.map f from w]
    change IsIso ((Stacks.DerivedIndexing.rightDerivedFunctorPlusNatTrans v).app K ≫
      (Functor.rightDerivedFunctorPlusComp G T).app K)
    infer_instance
  have := IsIso.of_isIso_comp_left ((Functor.rightDerivedFunctorPlusComp F T).app K)
    (T.rightDerivedFunctorPlus.map f)
  exact (NatIso.isIso_map_iff (etaleModuleDerivedRestrictionIsoInverseImagePlus Λ j) f).mp this

/-- For a complementary closed subscheme the whole obstruction to
`j_! K ⟶ Rj_* K` being an isomorphism is the restriction of `Rj_* K`
to that closed subscheme. -/
theorem openComparison_iff_boundary (i : Z ⟶ X) (j : U ⟶ X) [IsOpenImmersion j]
    (cover : Set.range j.base = (Set.range i.base)ᶜ)
    (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ U)) :
    IsIso ((etaleModuleDerivedExtensionByZeroToDirectImagePlus.{0,0} Λ j).app K) ↔
    IsZero ((D i).obj ((R j).obj K)) := by
  let f := (etaleModuleDerivedExtensionByZeroToDirectImagePlus.{0,0} Λ j).app K
  let E := (etaleModuleDerivedExtensionByZero.{0,0} Λ j).obj K
  have closedZero (q : ℤ) : IsZero ((H q).obj ((D i).obj E)) :=
    (isZero_etaleModuleInverseImage_extensionByZero Λ i j cover ((H q).obj K)).of_iso
      (etaleModuleDerivedInverseImagePlusHomologyIso Λ i E q ≪≫
       (etaleModuleInverseImage.{0,0} Λ i).mapIso (etaleModuleDerivedExtensionByZeroHomologyIso Λ j K q))
  constructor
  · intro hf
    have z : IsZero ((D i).obj E).obj :=
      (DerivedCategory.isZero_iff_forall_isZero_homology _).2 closedZero
    have source : IsZero ((D i).obj E) := by
      rw [IsZero.iff_id_eq_zero]
      apply DerivedCategory.Plus.ι.map_injective
      exact z.eq_of_src _ _
    exact source.of_iso ((D i).mapIso (asIso f)).symm
  · intro boundary
    have : IsIso ((D j).map f) := openComparison_restrict Λ j K
    apply (DerivedCategory.Plus.isIso_iff f).2
    intro q
    have pull (Y : Scheme.{0}) (g : Y ⟶ X) (h : IsIso ((H q).map ((D g).map f))) :
        IsIso ((etaleModuleInverseImage.{0,0} Λ g).map ((H q).map f)) := by
      exact (NatIso.isIso_map_iff (Stacks.Homology.derivedHomologyIso
        (etaleModuleInverseImage.{0,0} Λ g) q) f.hom).mp h
    have := pull U j (by infer_instance)
    have := pull Z i (by
      exact (closedZero q).isIso (Functor.map_isZero (H q) boundary) _)
    exact isIso_of_isIso_etaleModuleInverseImage Λ i j cover _

variable {Y : Scheme.{0}} {f : U ⟶ Y}

/-- Vanishing of the ordinary extension on the compactifying boundary
makes the canonical forget-supports map an isomorphism after pushforward. -/
theorem compactToStar_of_boundary (c : CompactificationOf (Over.mk f))
    (i : Z ⟶ _) (cover : Set.range c.immersion.base = (Set.range i.base)ᶜ)
    (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ U))
    (boundary : IsZero ((D i).obj ((R c.immersion).obj K))) :
    IsIso ((derivedLowerShriekToDirectImage.{0,0} Λ f c).app K) := by
  have := (openComparison_iff_boundary Λ i c.immersion cover K).2 boundary
  change IsIso ((R c.toBase).map _ ≫ (etaleModuleDerivedDirectImageComp _ _ _ _ _).inv.app K)
  infer_instance

variable (k : Type) [Field k] [Fintype k] [Finite Λ] (m : ℕ) (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
local notation "π" => fourierVectorBase k m
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "cπ" => j.baseChange (IsPullback.of_hasPullback (π) (π))

/-- The actual normalized Fourier comparison is invertible if the ordinary
derived extension of the paired input has zero restriction to infinity. -/
theorem normalizedVectorCompactToStar_of_boundary (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ (V)))
    (i : Z ⟶ (cπ).space) (cover : Set.range (cπ).immersion.base = (Set.range i.base)ᶜ)
    (boundary : IsZero ((D i).obj ((R (cπ).immersion).obj (fourierVectorIntegrand k m Λ ψ B o M)))) :
    IsIso ((normalizedVectorCompactToStar k m Λ ψ B o j).app M) := by
  let K := fourierVectorIntegrand k m Λ ψ B o M
  let u := (derivedLowerShriekToDirectImage.{0,0} Λ (pullback.snd (π) (π)) (cπ)).app K
  have : IsIso u := compactToStar_of_boundary Λ (cπ) i cover K boundary
  change IsIso ((shiftFunctor _ (m:ℤ)).map u)
  infer_instance

end DimensionGrowth.Fourier
