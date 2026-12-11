/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseThreeSpaceSmoothModel
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.MethodeDeLa.PrimeToEllConnectedCover
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LocallyConstantDevissage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafEffacementCriterion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel
import StacksFrontier.Homology.DerivedIndexing.Basic

/-! Ordinary first direct images at arbitrary boundary and unipotent monodromy.
At all positive prime-power precisions only connected prime-to-ℓ covers of
a principal open contribute a geometric input to the three-dimensional truncation. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
  Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "Λ" => ZMod ℓ
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (Λ) f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} (Λ) f
local notation "E" T:arg => unitSheaf (X := T) ℓ

/-- A filtration with constant rank-one quotients transfers any Serre
property of a fixed ordinary direct image from the residue sheaf. -/
theorem constantFiltration_directImage_serre {S Y : Scheme.{0}} (j : S ⟶ Y) (q : ℕ)
    (P : ObjectProperty (EtaleModules.{0,0} (Λ) Y)) [P.IsSerreClass]
    (c : P (((D j).rightDerived q).obj (E S))) (G : EtaleModules.{0,0} (Λ) S)
    (Z : RelSeries (ConstantRankOneStep.{0} ℓ G))
    (zero : IsZero (Subobject.underlying.obj Z.head)) (last : IsIso Z.last.arrow) :
    P (((D j).rightDerived q).obj G) := by
  let H := (D j).rightDerived q
  let δ := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (D j)
  have : H.Additive := δ.additive q
  have each (a : Fin (Z.length+1)) : P (H.obj (Subobject.underlying.obj (Z a))) := by
    induction a using Fin.induction with
    | zero => exact P.prop_of_isZero (H.map_isZero zero)
    | succ a ih =>
      obtain ⟨hle,⟨e⟩⟩ := Z.step a
      let u := Subobject.ofLE _ _ hle
      let t := ShortComplex.mk u (cokernel.π u) (cokernel.condition u)
      have ex : t.ShortExact := ⟨ShortComplex.exact_cokernel _⟩
      exact P.prop_X₂_of_exact (δ.exact_map ex q) ih (P.prop_of_iso (H.mapIso e.symm) c)
  exact P.prop_of_iso (H.mapIso (asIso Z.last.arrow)) (each (Fin.last _))

/-- A filtration with constant residue-field quotients passes constructibility at
each single ordinary derived degree from the constant sheaf to the given sheaf. -/
theorem constantFiltration_directImage_constructible {S Y : Scheme.{0}} [IsNoetherian Y]
    (j : S ⟶ Y) (q : ℕ) (c : IsConstructibleEtaleModule (Λ) (((D j).rightDerived q).obj (E S)))
    (G : EtaleModules.{0,0} (Λ) S) (Z : RelSeries (ConstantRankOneStep.{0} ℓ G))
    (zero : IsZero (Subobject.underlying.obj Z.head)) (last : IsIso Z.last.arrow) :
    IsConstructibleEtaleModule (Λ) (((D j).rightDerived q).obj G) := by
  have : (IsConstructibleEtaleModule (X := Y) (Λ)).IsSerreClass := constructibleSerre (Λ) Y
  exact constantFiltration_directImage_serre ℓ j q _ c G Z zero last

variable (k : Type) [Field k] (m : ℕ)
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))

/-- [Stacks, Tag 0A3R] reduces the ordinary R¹ on a fixed nonempty open in any
dimension to the constant residue sheaf on the connected covers of degree prime
to ℓ. The complement may have singularities in arbitrary codimension. -/
theorem vectorOpen_firstDirectImage_of_primeToCovers (W : (V).Opens) (ne : (W : Set (V)).Nonempty)
    (cov : ∀ (S : Scheme.{0}) (v : S ⟶ W.toScheme) [IsFinite v] [Etale v] [ConnectedSpace S]
      (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank v d], ¬ ℓ ∣ d →
      IsConstructibleEtaleModule (Λ) (((D (v ≫ W.ι)).rightDerived 1).obj (E S)))
    (L : EtaleModules.{0,0} (Λ) W.toScheme)
    (ls : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (Λ) W.toScheme.smallEtaleTopology L) :
    IsConstructibleEtaleModule (Λ) (((D W.ι).rightDerived 1).obj L) := by
  have : Nonempty W.toScheme := ne.to_subtype
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  obtain ⟨S,v,d,fin,et,conn,rk,nd,Z,zero,last⟩ :=
    exists_connected_primeToEll_finiteEtale_relSeries_constantRankOneStep (Fact.out : ℓ.Prime) L ls
  have : Surjective v := surjective_of_finiteEtale_of_connectedSpace v
  let u := (etaleModuleInverseImageAdj.{0,0} (Λ) v).unit.app L
  have : Mono u := mono_etaleModuleInverseImageAdj_unit_app (Λ) v L
  let t := ShortComplex.mk u (cokernel.π u) (cokernel.condition u)
  have ex : t.ShortExact := ⟨ShortComplex.exact_cokernel _⟩
  have lc := Stacks.ConstantSheaf.isFiniteTypeLocallyConstantModuleSheaf_cokernel.{0,1,0,0} _ (Λ) u ls
    (isFiniteTypeLocallyConstant_directImage_inverseImage (Λ) v L ls)
  let P := IsConstructibleEtaleModule (X:=(V)) (Λ)
  have : P.IsSerreClass := constructibleSerre (Λ) (V)
  let δ := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (D W.ι)
  apply P.prop_X₂_of_exact (δ.exact_δ₂ ex 0)
  · exact P.prop_of_iso ((D W.ι).rightDerivedZeroIsoSelf.app t.X₃).symm
      (vectorLisse_denseDirectImage_constructible k m (Λ) W ne _ lc)
  · exact P.prop_of_iso (finitePrefix_rightDerivedDirectImageIso (Λ) v W.ι _ 1)
      (constantFiltration_directImage_constructible ℓ (v ≫ W.ι) 1 (cov S v d nd) _ Z zero last)

/-- A residue local system with ℓ-group geometric monodromy has constructible
ordinary R¹ on every nonempty open of smooth affine space. No smooth model
of its cover is required. -/
theorem vectorOpen_firstDirectImage_of_primeMonodromy [IsAlgClosed k] (hi : IsUnit (ℓ : k))
    (W : (V).Opens) (ne : (W : Set (V)).Nonempty)
    (G : EtaleModules.{0,0} (Λ) W.toScheme)
    (ls : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (Λ) W.toScheme.smallEtaleTopology G)
    (x : GeometricPoint W.toScheme)
    (mon : have : Nonempty W.toScheme := ne.to_subtype
      have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
      let B := BigEtaleSite.containing W.toScheme
      let X := B.obj W.toScheme (BigEtaleSite.contains_containing W.toScheme)
      let Y := (representingCover B X).obj (zmodFibreSetSheaf ℓ B X ⟨G,ls⟩)
      ∀ σ : EtaleFundamentalGroup W.toScheme x, ∃ b : ℕ,
        ∀ t : (finiteEtaleFiberFunctor x).obj Y, ((σ ^ (ℓ ^ b)).asIso.app Y).hom t = t) :
    IsConstructibleEtaleModule (Λ) (((D W.ι).rightDerived 1).obj G) := by
  have : Nonempty W.toScheme := ne.to_subtype
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  let B := BigEtaleSite.containing W.toScheme
  let X := B.obj W.toScheme (BigEtaleSite.contains_containing W.toScheme)
  have : ConnectedSpace X.obj := inferInstanceAs (ConnectedSpace W.toScheme)
  obtain ⟨Z,zero,last⟩ := exists_relSeries_constantRankOneStep_of_monodromy (B:=B) (X:=X) (x:=x)
    (Fact.out : ℓ.Prime) G ls _ (Iso.refl _) mon
  apply constantFiltration_directImage_constructible ℓ W.ι 1 _ G Z zero last
  let p := fourierVectorBase k m
  have : SmoothOfRelativeDimension m p := by
    apply HasRingHomProperty.Spec_iff.mpr
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap m).mpr
        (Stacks.Flatness.isStandardSmoothOfRelativeDimension_mvPolynomial k m))
  simpa only [Category.comp_id] using
    (smoothProperModel_open_firstResidue k ℓ hi p (𝟙 (V)) m W ne)

section Three
variable [IsAlgClosed k]
local notation "V₃" => Spec (.of (MvPolynomial (Fin 3) k))
local notation "O" g:arg => (PrimeSpectrum.basicOpen g : (V₃).Opens)

/-- For *all* finite prime-power levels of the original three-space, it suffices
to test the one-dimensional prime field on connected finite étale covers of
principal opens of degree prime to ℓ. No higher ordinary direct-image degree is used. -/
theorem hasThreeSpacePerverseTruncations_of_basicPrimeToCovers (hi : IsUnit (ℓ : k))
    (cov : ∀ (g : MvPolynomial (Fin 3) k), g ≠ 0 → ∀ (S : Scheme.{0})
      (v : S ⟶ (Scheme.Opens.toScheme (X := (V₃)) (O g))) [IsFinite v] [Etale v] [ConnectedSpace S]
      (d : ℕ) [Stacks.Morphisms.IsFiniteLocallyFreeOfRank v d], ¬ ℓ ∣ d →
      IsConstructibleEtaleModule (Λ) (((D (v ≫ (Scheme.Opens.ι (X:=(V₃)) (O g)))).rightDerived 1).obj (E S)))
    (a : ℕ) : HasVectorPerverseTruncations k 3 (ZMod (ℓ^(a+1))) := by
  apply hasThreeSpacePerverseTruncations_of_basicResidueCovers ℓ a k hi
  intro g nz S v _ _ _
  let W : (V₃).Opens := O g
  have ne : (W : Set (V₃)).Nonempty := by
    refine ⟨⟨⊥,Ideal.isPrime_bot⟩,?_⟩
    exact (Ideal.mem_bot.not.mpr nz)
  let M := ModuleCat.of (Λ) (ULift.{1} (Λ))
  have fg : Module.Finite (Λ) M := Module.Finite.equiv (ULift.moduleEquiv (R:=Λ) (M:=Λ)).symm
  apply (vectorOpen_firstDirectImage_iff_finiteCovers (Λ) k 3 W ne).mp _ S v M fg
  exact vectorOpen_firstDirectImage_of_primeToCovers ℓ k 3 W ne (cov g nz)
end Three
end DimensionGrowth.Fourier
