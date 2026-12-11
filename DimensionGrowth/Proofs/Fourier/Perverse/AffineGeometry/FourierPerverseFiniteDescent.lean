/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseSimpleMonodromy
public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseStratumFiniteDirect
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.FiniteDirectImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafEffacementCriterion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.InverseImageNoPunctualSections
import StacksFrontier.Homology.DerivedIndexing.Basic

/-! Ordinary first direct-image finiteness descends through finite covers,
including covers ramified along the boundary and covers of degree divisible
by the coefficient characteristic. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
open Stacks.GroupCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "D" r:arg f:arg => etaleModuleDirectImage.{0,0} r f
local notation "I" r:arg f:arg => etaleModuleInverseImage.{0,0} r f
local notation "V" k:arg m:arg => Spec (.of (MvPolynomial (Fin m) k))

/-- Finiteness in any individual degree passes along a finite final map
to a Noetherian scheme by exactness of its pushforward and Stacks Tag 095R. -/
theorem directImage_constructible_of_finitePostcomposition {S Z Y : Scheme.{0}} [IsNoetherian Y]
    (i : S ⟶ Z) (π : Z ⟶ Y) [IsFinite π] (q : ℕ) (F : EtaleModules.{0,0} Λ S)
    (h : IsConstructibleEtaleModule Λ (((D Λ i).rightDerived q).obj F)) :
    IsConstructibleEtaleModule Λ (((D Λ (i ≫ π)).rightDerived q).obj F) := by
  have : IsLocallyNoetherian Y := IsNoetherian.toIsLocallyNoetherian
  have : LocallyOfFiniteType π := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType π).mp inferInstance).2
  have : LocallyOfFinitePresentation π := AlgebraicGeometry.instLocallyOfFinitePresentationOfIsLocallyNoetherianOfLocallyOfFiniteType π
  let B := BigEtaleSite.ofSet ({Z,Y} : Set Scheme.{0})
  have hz : B.Contains Z := BigEtaleSite.contains_ofSet _ (by simp)
  have hy : B.Contains Y := BigEtaleSite.contains_ofSet _ (by simp)
  let f : B.obj Z hz ⟶ B.obj Y hy := ObjectProperty.homMk π
  have : IsFinite (B.inclusion.map f) := inferInstanceAs (IsFinite π)
  have : LocallyOfFinitePresentation (B.inclusion.map f) := inferInstanceAs (LocallyOfFinitePresentation π)
  have : CompactSpace (B.obj Z hz).obj := QuasiCompact.compactSpace_of_compactSpace π
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian π
  have : QuasiSeparatedSpace (B.obj Z hz).obj := inferInstanceAs (QuasiSeparatedSpace Z)
  let e := (Functor.rightDerivedIsoOfNatIso (etaleModuleDirectImageComp.{0,0} Λ i π _ rfl) q).symm ≪≫
    Functor.rightDerivedCompIso (D Λ i) (D Λ π) q
  apply (IsConstructibleEtaleModule (X := Y) Λ).prop_of_iso (e.app F).symm
  exact (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ B hy _).mpr
    (isConstructibleEtaleModule_directImage_of_isFinite B Λ f
      ((isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ B hz _).mp h))

/-- A finite surjection over the original open suffices to descend ordinary
degree-one finiteness if it is étale on that open. Its extension to the
ambient scheme need only be finite. -/
theorem vectorOpen_firstDirectImage_of_finiteDescent (k : Type) [Field k] (m : ℕ)
    (W : (V k m).Opens) (ne : (W : Set (V k m)).Nonempty)
    {S Z : Scheme.{0}} (v : S ⟶ W.toScheme) [IsFinite v] [Etale v] [Surjective v]
    (i : S ⟶ Z) (π : Z ⟶ (V k m)) [IsFinite π] (fac : v ≫ W.ι = i ≫ π)
    (L : EtaleModules.{0,0} Λ W.toScheme)
    (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ W.toScheme.smallEtaleTopology L)
    (upstairs : IsConstructibleEtaleModule Λ
      (((D Λ i).rightDerived 1).obj ((I Λ v).obj L))) :
    IsConstructibleEtaleModule Λ (((D Λ W.ι).rightDerived 1).obj L) := by
  let F := (I Λ v).obj L
  let u := (etaleModuleInverseImageAdj.{0,0} Λ v).unit.app L
  have : Mono u := mono_etaleModuleInverseImageAdj_unit_app Λ v L
  let A := ShortComplex.mk u (cokernel.π u) (cokernel.condition u)
  have seq : A.ShortExact := ⟨ShortComplex.exact_cokernel _⟩
  have lc := Stacks.ConstantSheaf.isFiniteTypeLocallyConstantModuleSheaf_cokernel.{0,1,0,0} _ Λ u loc
    (isFiniteTypeLocallyConstant_directImage_inverseImage Λ v L loc)
  let C := IsConstructibleEtaleModule (X := (V k m)) Λ
  have : C.IsSerreClass := constructibleSerre Λ _
  let δ := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (D Λ W.ι)
  apply C.prop_X₂_of_exact (δ.exact_δ₂ seq 0)
  · exact C.prop_of_iso ((D Λ W.ι).rightDerivedZeroIsoSelf.app A.X₃).symm
      (vectorLisse_denseDirectImage_constructible k m Λ W ne _ lc)
  · apply C.prop_of_iso (finitePrefix_rightDerivedDirectImageIso Λ v W.ι F 1)
    rw [fac]
    exact directImage_constructible_of_finitePostcomposition Λ i π 1 F upstairs


variable (k : Type) [Field k] [IsAlgClosed k] (ℓ a : ℕ) [Fact ℓ.Prime] (hi : IsUnit (ℓ : k))
local notation "R" => ZMod (ℓ ^ (a+1))

/-- On the source of a finite map of affine spaces one may take a
curve-parameter filtration with distinct parameters. The map may be ramified
along the boundary and its deck group need not preserve the filtration. -/
def HasFiniteCoverCurveFiltration (m : ℕ) (W : (V k m).Opens)
    (L : EtaleModules.{0,0} (R) W.toScheme) : Prop :=
  ∃ (n : ℕ) (T : (V k n).Opens), (T : Set (V k n)).Nonempty ∧
    ∃ (π : (V k n) ⟶ (V k m)) (v : T.toScheme ⟶ W.toScheme),
      IsFinite π ∧ IsFinite v ∧ Etale v ∧ Surjective v ∧ v ≫ W.ι = T.ι ≫ π ∧
        IsCurveParameterFiltered k (R) n T ((I (R) v).obj L)

include hi in
/-- Constructibility of the original R¹ for a local system filtered by
curve parameters after a finite cover. -/
theorem vectorOpen_firstDirectImage_of_finiteCoverCurveFiltration (m : ℕ) (W : (V k m).Opens)
    (ne : (W : Set (V k m)).Nonempty) (L : EtaleModules.{0,0} (R) W.toScheme)
    (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (R) W.toScheme.smallEtaleTopology L)
    (h : HasFiniteCoverCurveFiltration k ℓ a m W L) :
    IsConstructibleEtaleModule (R) (((D (R) W.ι).rightDerived 1).obj L) := by
  obtain ⟨n,T,nt,π,v,fin,fv,et,sur,fac,hf⟩ := h
  apply vectorOpen_firstDirectImage_of_finiteDescent (R) k m W ne v T.ι π fac L loc
  obtain ⟨_,hc⟩ := curveParameterFiltered_firstDirectImage k ℓ a hi n T T nt le_rfl _ hf
  have same : (V k n).homOfLE (le_refl T) = 𝟙 T.toScheme := by
    rw [← cancel_mono T.ι, Scheme.homOfLE_ι, Category.id_comp]
  rw [same] at hc
  exact (IsConstructibleEtaleModule (X := V k n) (R)).prop_of_iso
    (((D (R) T.ι).rightDerived 1).mapIso ((etaleModuleInverseImageIdIso.{0,0} (R) T.toScheme).app _)) hc

local notation "V₃" => V k 3
local notation "Wg" g:arg => (PrimeSpectrum.basicOpen g : (V₃).Opens)
local notation "site" W:arg => BigEtaleSite.containing (Scheme.Opens.toScheme (X := V₃) W)
local notation "item" W:arg => (site W).obj (Scheme.Opens.toScheme (X := V₃) W) (BigEtaleSite.contains_containing _)

include hi in
/-- The full three-dimensional truncation at this precision only requires
ordinary R¹ for simple monodromy modules lacking a curve filtration after
all finite covers in the stated class. -/
theorem hasThreeSpacePerverseTruncations_of_remainingFiniteCoverMonodromy
    (test : ∀ (g : MvPolynomial (Fin 3) k), g ≠ 0 → ∀ [ConnectedSpace (Scheme.Opens.toScheme (X := V₃) (Wg g))]
      (x : GeometricPoint (Scheme.Opens.toScheme (X := V₃) (Wg g)))
      (N : FiniteTypeContinuousModule.{0,1,1} (R) (EtaleFundamentalGroup (Scheme.Opens.toScheme (X := V₃) (Wg g)) x)),
      Simple N →
      let F := (representationSheaf (site (Wg g)) (item (Wg g)) x (R)).obj N
      ¬HasFiniteCoverCurveFiltration k ℓ a 3 (Wg g) F →
        IsConstructibleEtaleModule (R) (((D (R) (Scheme.Opens.ι (X := V₃) (Wg g))).rightDerived 1).obj F)) :
    HasVectorPerverseTruncations k 3 (R) := by
  apply hasThreeSpacePerverseTruncations_of_remainingSimpleMonodromy k ℓ a hi
  intro g hg conn x N hs
  dsimp only
  intro _
  let W : (V₃).Opens := Wg g
  let F := (representationSheaf (site W) (item W) x (R)).obj N
  by_cases h : HasFiniteCoverCurveFiltration k ℓ a 3 W F
  · have ne : (W : Set (V₃)).Nonempty := ⟨⟨⊥,Ideal.isPrime_bot⟩,Ideal.mem_bot.not.mpr hg⟩
    let A := (finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite (site W) (item W) x (R)).inverse.obj N
    have loc := isLocallyConstantWith_of_iso.{0} (R) _
      ((representationSheafIsoFiniteTypeLocallyConstant (site W) (item W) x (R)).app N).symm A.property
    exact vectorOpen_firstDirectImage_of_finiteCoverCurveFiltration k ℓ a hi 3 W ne F loc h
  · exact test g hg x N hs h

local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} (R) (V₃)) i
local notation "P" => vectorBoundedConstructible k 3 (R)
local notation "upper" => vectorUpperCondition k 3 (R) 0

include hi in
/-- Even a ramified or inseparable finite cover of the original open is
allowed if its source lies in a proper model carrying a smooth curve
parameter for the pullback of the bottom sheaf. The finite curve cover
used to trivialize that pullback may ramify independently. -/
theorem threeSpacePerverseTruncation_of_coveredCurveParameter (K : (P).FullSubcategory)
    (ge : K.obj.IsGE (-2)) (le : K.obj.IsLE 0)
    (W : (V₃).Opens) (ne : (W : Set (V₃)).Nonempty)
    (ls : ∀ i : ℤ, -2 ≤ i → i ≤ 0 → Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (R)
      W.toScheme.smallEtaleTopology ((I (R) W.ι).obj ((H i).obj K.obj)))
    {S Z U Cb : Scheme.{0}} [ConnectedSpace S] (v : S ⟶ W.toScheme) [IsFinite v] [Surjective v]
    (t : S ⟶ Z) [IsOpenImmersion t] (π : Z ⟶ (V₃)) [IsProper π] (fac : v ≫ W.ι = t ≫ π)
    (p : Cb ⟶ Spec (.of k)) [IsProper p] (j : U ⟶ Cb) [IsOpenImmersion j]
    [IsCurve k (j ≫ p)] [Smooth (j ≫ p)] (φ : Z ⟶ Cb) [Smooth φ]
    (w : S ⟶ U) (comp : w ≫ j = t ≫ φ) (L : EtaleModules.{0,0} (R) U)
    (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (R) U.smallEtaleTopology L)
    (param : (I (R) v).obj ((I (R) W.ι).obj ((H (-2:ℤ)).obj K.obj)) ≅ (I (R) w).obj L) :
    (upper).extensionProduct (upper).rightOrthogonal K := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian π
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace π
  have : IsNoetherian Z := ⟨⟩
  obtain ⟨T,Y,d,b,f,q,n,M,fd,et,sur,nt,ob,ff,iy,sm,h,fg,⟨e⟩⟩ :=
    curveParameter_smoothTrivializingModel k p j (R) φ t w comp L loc
  apply threeSpacePerverseTruncation_of_smoothTrivializingModel k ℓ hi a K ge le W ne ls
    (d ≫ v) b (f ≫ π) _ q n M fg
  · exact (etaleModuleInverseImageCompIso.{0,0} (R) d v).app _ ≪≫ (I (R) d).mapIso param ≪≫ e
  · rw [Category.assoc,fac,← Category.assoc,h,Category.assoc]

end DimensionGrowth.Fourier
