/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierLineAllFrequencies
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.EtaleModuleBalancedTensor

/-! Vanishing of the restriction of the entire derived open image to the
closed divisor at infinity in the reciprocal input chart. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
open EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An étale derived pullback is zero when all cohomology stalks along
its geometric points are zero. -/
theorem frequencyPlane_restrictionZero {X Y : Scheme.{0}} (Λ : Type) [CommRing Λ] (i : Y ⟶ X)
    (M : DerivedCategory (EtaleModules.{0,0} Λ X)) (hz : ∀ (z : GeometricPoint Y) (n : ℤ),
      IsZero ((Scheme.pointSmallEtale (z.hom ≫ i)).sheafFiber.obj ((DerivedCategory.homologyFunctor _ n).obj M))) :
    IsZero ((etaleModuleDerivedInverseImage.{0,0} Λ i).obj M) := by
  apply (DerivedCategory.isZero_iff_forall_isZero_homology _).2
  intro n
  apply isZero_of_forall_isZero_etaleModuleSheafFiber
  intro z
  let iso := ((etaleModuleInverseImage.{0,0} Λ i).mapDerivedCategoryHomologyFunctorIso n).app M
  exact (hz z n).of_iso ((Scheme.pointSmallEtale z.hom).sheafFiber.mapIso iso ≪≫
    (arithmeticPointStalkIso (A := ModuleCat.{1} Λ) z.hom i (z.hom ≫ i) rfl).app _)

variable (k : Type) [Field k] [Fintype k] {T : Type} [CommRing T] [IsDomain T] [IsIntegrallyClosed T] [Algebra k T]
local notation "Base" F:arg => Polynomial F
local notation "ξ" F:arg => (Polynomial.X : Polynomial F)
local notation "R" F:arg => Polynomial (Polynomial F)
local notation "y" F:arg => (Polynomial.X : Polynomial (Polynomial F))
local notation "r" F:arg => algebraMap (Base F) (R F) (ξ F)
local notation "U" F:arg => Localization.Away (ξ F)
local notation "W" F:arg => Localization.Away (r F)
local notation "V" F:arg d:arg => Localization.Away (algebraMap (Base F) (Localization.Away d) (ξ F))
local notation "Cov" E:arg F:arg => AdjoinRoot (infinityFinitePolynomial (Fintype.card E) (ξ F) (-1 : (Polynomial F)ˣ))
local notation "c" E:arg F:arg => algebraMap (Base F) (Cov E F) (ξ F)
local notation "Vup" E:arg F:arg d:arg => Localization.Away (algebraMap (Cov E F) (Localization.Away d) (c E F))
local notation "uu" F:arg => IsLocalization.Away.map (U F) (W F) (algebraMap (Base F) (R F)) (ξ F)
local notation "α" F:arg => (uu F) (IsLocalization.Away.invSelf (S := U F) (ξ F)) *
  algebraMap (R F) (W F) (y F)
attribute [local instance] frequencyPlane_domain
local instance (A : Type) [CommRing A] [IsDomain A] : ConnectedSpace (Spec (.of A)) := inferInstance

/-- The closed frequency line at reciprocal coordinate zero. -/
@[expose] def frequencyPlane_infinity (k : Type) [CommRing k] : Spec (.of (Polynomial k)) ⟶ Spec (.of (R k)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (Polynomial.evalRingHom (0:k))))

private theorem infinity_zero (k : Type) [CommRing k] (z : GeometricPoint (Spec (.of (Polynomial k)))) :
    (Spec.preimage (z.hom ≫ frequencyPlane_infinity k)).hom (r k) = 0 := by
  rw [frequencyPlane_infinity,Spec.preimage_comp,Spec.preimage_map]
  change (Spec.preimage z.hom).hom ((Polynomial.mapRingHom (Polynomial.evalRingHom (0:k))) (Polynomial.C (ξ k))) = 0
  simp

variable (p e : ℕ) [Fact p.Prime] [CharP k p] (size : Fintype.card k = p^e)
  (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (order : IsUnit (Fintype.card k : Λ)) (sum : ∑ a : k, ψ a = 0)
  (K : DerivedCategory (EtaleModules.{0,0} Λ (Spec (.of (U T))))) (l : ℤ) (lo : K.IsGE l)
  (N : ℕ) (pos : 0 < N) (unit : IsUnit (N : k)) (van : (N : Λ) = 0)
  (site : BigEtaleSite.{0}) (sa : schemeSizeBelow site.cutoff (Spec (.of (W T))))
  (sn : schemeSizeBelow site.cutoff (Spec (.of (V T (y T)))))
  (sz : schemeSizeBelow site.cutoff (Spec (.of (V T ((y T)+1)))))
  (su : schemeSizeBelow site.cutoff (Spec (.of (Vup k T ((Polynomial.X : Polynomial (Cov k T))+1)))))
  (sv : schemeSizeBelow site.cutoff (Spec (.of (Vup k T (Polynomial.X : Polynomial (Cov k T))))))
  (za : GeometricPoint (Spec (.of (W T))))
local notation "pb" f:arg => etaleModuleDerivedInverseImage.{0,0} Λ f
local notation "h" => Spec.map (CommRingCat.ofHom (uu T))
local notation "pf" => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ (Spec.algebraMap (R T) (W T))
local notation "t" => etaleDerivedTensor.{0,0} Λ (Spec (.of (W T)))
local notation "s" => DerivedCategory.singleFunctor (EtaleModules.{0,0} Λ (Spec (.of (W T)))) 0
local notation "L" o:arg => artinSchreierLevelSheaf k (W T) (α T) Λ ψ site sa za o

include size order sum lo pos unit van sn sz su sv in
/-- The derived restriction of the original open direct image to the entire
frequency line at infinity vanishes. -/
theorem frequencyPlane_infinityZero (o : (finiteEtaleFiberFunctor za).obj (cover k (W T) (α T))) :
    IsZero ((pb (frequencyPlane_infinity T)).obj ((pf).obj (((t).obj ((s).obj (L o))).obj ((pb (h)).obj K)))) := by
  apply frequencyPlane_restrictionZero
  intro z n
  exact frequencyPlane_boundary k p e size Λ ψ order sum K l lo N pos unit van
    (z.map (frequencyPlane_infinity T)) (infinity_zero T z) n site sa sn sz su sv za o

end DimensionGrowth.Fourier
