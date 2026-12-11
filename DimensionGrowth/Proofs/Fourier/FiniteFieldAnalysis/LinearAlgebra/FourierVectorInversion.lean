/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierGraphSupport
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteStalkIntegration
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierDiagonalOrientation
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierInputPullback
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorNegation
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformConstructible
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesCtfPullback
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ThickeningInvariance

/-! Global inversion of the finite Fourier square as compact integration along
the antidiagonal followed by its negation map to the output. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.Blowup Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
variable (k : Type) [Field k] [Fintype k] (m : ℕ) {Λ : Type} [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ)
    (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "π" => fourierVectorBase k m
local notation "pair" => pullback (π) (π)
local notation "p₁" => pullback.fst (π) (π)
local notation "p₂" => pullback.snd (π) (π)
local notation "iΔ" => vectorAntidiagonal k m
local notation "P" => MvPolynomial (Fin m) k
local notation "V" => Spec (.of (P))
local notation "var" => (MvPolynomial.X : Fin m → (P))
local notation "r" => Spec.map (CommRingCat.ofHom (MvPolynomial.C : (P) →+* MvPolynomial (Fin m) (P)))
local notation "D" b => etaleModuleDerivedInverseImagePlus.{0,0} Λ b
local notation "S" t => DerivedCategory.Plus.singleFunctor _ t

/-- For a bounded constructible input the normalized Fourier square is
ordinary compact integration along the affine m-space over the graph, pushed
to the output by negation and shifted by [2m]. -/
theorem normalizedVectorSquare_graph
    (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (jo : CompactificationOf (Over.mk (vectorOuterProjection k m)))
    (jp : CompactificationOf (Over.mk (pullback.snd (fourierVectorBase k m) (fourierVectorBase k m))))
    (jr : CompactificationOf (Over.mk (r)))
    (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ))
    (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ (V))) (lo : ℤ) (n : ℕ)
    (lower : M.IsGE lo) (upper : M.IsLE (lo+n))
    (co : ∀ d, lo ≤ d → d ≤ lo+n → IsConstructibleEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor _ d).obj M)) :
    Nonempty ((normalizedVectorTransform k m Λ ψ B o j).obj ((normalizedVectorTransform k m Λ ψ B o j).obj M) ≅
      ((derivedLowerShriek.{0,0} ((iΔ) ≫ (p₂)) (jp.restrictClosed (iΔ)) Λ).obj
        ((derivedLowerShriek.{0,0} (r) jr Λ).obj ((D (r)).obj M)))⟦2*(m:ℤ)⟧) := by
  let N := (D (p₁)).obj M
  obtain ⟨l,u,c⟩ := inverseImage_boundedConstructible (p₁) M lo n lower upper co
  let a := (normalizedVectorSquare_iterated k m Λ ψ B o j jo jp M)
  let b := (vectorMiddle_pushGraph k m ψ B o jo sum unit N lo n l u c (p₂) jp).some
  let e := vectorMiddle_diagonalIso k m ψ B o jo jr (var) N
  let idPull : (D (𝟙 (V))) ≅ 𝟭 _ := Stacks.DerivedFunctor.mapDerivedCategoryPlusNatIso
    (etaleModuleInverseImageIdIso.{0,0} Λ (V)) ≪≫ Functor.mapDerivedCategoryPlusIdIso
  let f : (D (iΔ)).obj N ≅ M := ((etaleModuleDerivedInverseImagePlusCompIsoAny Λ (iΔ) (p₁)).app M).symm ≪≫
    eqToIso (by rw [vectorAntidiagonal_first]) ≪≫ idPull.app M
  let G := derivedLowerShriek.{0,0} ((iΔ) ≫ (p₂)) (jp.restrictClosed (iΔ)) Λ
  let R := derivedLowerShriek.{0,0} (r) jr Λ
  exact ⟨a ≪≫ (shiftFunctor _ (2*(m:ℤ))).mapIso (b ≪≫ G.mapIso (e ≪≫ R.mapIso ((D (r)).mapIso f)))⟩

private theorem square_single_of_compact
    (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (jr : CompactificationOf (Over.mk (r)))
    (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ))
    (M N : EtaleModules.{0,0} Λ (V)) (constructible : IsConstructibleEtaleModule Λ M)
    (integral : (derivedLowerShriek.{0,0} (r) jr Λ).obj
      ((S 0).obj ((etaleModuleInverseImage.{0,0} Λ (r)).obj M)) ≅ (S (2*(m:ℤ))).obj N) :
    let F := normalizedVectorTransform k m Λ ψ B o j
    Nonempty (F.obj (F.obj ((S 0).obj M)) ≅
      (S 0).obj ((etaleModuleDirectImage.{0,0} Λ (vectorNegation k m)).obj N)) := by
  let g := (iΔ) ≫ (p₂)
  let d : ℤ := 2*(m:ℤ)
  let jo := j.baseChange (vectorOuter_isPullback k m)
  let jp := j.baseChange (IsPullback.of_hasPullback (π) (π))
  let R := derivedLowerShriek.{0,0} (r) jr Λ
  let G := derivedLowerShriek.{0,0} g (jp.restrictClosed (iΔ)) Λ
  let K := (S 0).obj M
  have co (i : ℤ) (l : 0 ≤ i) (h : i ≤ 0+(0:ℕ)) :
      IsConstructibleEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor _ i).obj K) := by
    obtain rfl : i = 0 := by omega
    exact (IsConstructibleEtaleModule Λ).prop_of_iso
      ((DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso _).app M).symm
      constructible
  let graph := (normalizedVectorSquare_graph k m ψ B o j jo jp jr sum unit K 0 0
    (by dsimp [K]; infer_instance) (by dsimp [K]; infer_instance) co).some
  let pull := (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle
    (etaleModuleInverseImage.{0,0} Λ (r)) 0).app M
  let changeCompact := isoOfIsTorsionPlusι
    (derivedLowerShriekCompactificationIso g (jp.restrictClosed (iΔ)) (CompactificationOf.ofProper g) Λ)
  let dir := etaleModuleDirectImage.{0,0} Λ g
  have : UniversalHomeomorphism g :=
    (universalHomeomorphism_iff_integral_universallyInjective_surjective g).mpr
      ⟨inferInstance,inferInstance,⟨(Scheme.homeoOfIso (asIso g)).surjective⟩⟩
  have := isEquivalence_etaleModuleDirectImage_of_universalHomeomorphism.{0,0} Λ g
  let push : G.obj ((S d).obj N) ≅ (S d).obj (dir.obj N) := changeCompact.app _ ≪≫
    (derivedLowerShriekOfProperIso Λ g).app _ ≪≫
    ((Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso dir d).app N).symm
  let cancel := ((DerivedCategory.Plus.singleFunctors _).shiftIso d 0 d (by omega)).app (dir.obj N)
  exact ⟨graph ≪≫ (shiftFunctor _ d).mapIso (G.mapIso (R.mapIso pull ≪≫ integral) ≪≫ push) ≪≫
    cancel ≪≫ eqToIso (by dsimp [dir,g]; rw [vectorAntidiagonal_second])⟩

/-- On a finite locally free sheaf, the two normalizations cancel the compact
degree of affine space. The resulting sheaf is the arithmetic orientation
twist transported by the negation automorphism in degree zero. -/
theorem normalizedVectorSquare_locallyFree
    (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (jl : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ))
    (M : EtaleModules.{0,0} Λ (V)) (free : IsLocallyFreeEtaleModule Λ M) :
    let F := normalizedVectorTransform k m Λ ψ B o j
    Nonempty (F.obj (F.obj ((S 0).obj M)) ≅ (S 0).obj
      ((etaleModuleDirectImage.{0,0} Λ (vectorNegation k m)).obj
        (orientationTwist k Λ (P) jl m M))) := by
  have : LocallyOfFiniteType (r) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : QuasiCompact (r) := quasiCompact_of_compactSpace (r)
  let jr : CompactificationOf (Over.mk (r)) := IsCofiltered.nonempty.some
  exact square_single_of_compact k m ψ B o j jr sum unit M _
    (isConstructibleEtaleModule_of_isLocallyFreeEtaleModule Λ free)
    (vectorSpace_orientation k Λ (P) jl unit m jr M free).some

/-- For every constructible coefficient sheaf the square is a single sheaf
in degree zero. Transporting it back by negation preserves the cardinality
of every geometric stalk, also for nonfree finite modules. -/
theorem normalizedVectorSquare_constructible
    (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (jl : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ))
    (M : EtaleModules.{0,0} Λ (V)) (co : IsConstructibleEtaleModule Λ M) :
    let F := normalizedVectorTransform k m Λ ψ B o j
    ∃ N : EtaleModules.{0,0} Λ (V),
      Nonempty (F.obj (F.obj ((S 0).obj M)) ≅
        (S 0).obj ((etaleModuleDirectImage.{0,0} Λ (vectorNegation k m)).obj N)) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (w : Spec (.of Ω) ⟶ (V)),
        let fibre := etaleModuleInverseImage.{0,0} Λ w ⋙ etaleModuleGlobalSections.{0,0} Λ (Spec (.of Ω))
        Nat.card (fibre.obj N) = Nat.card (fibre.obj M) := by
  have : LocallyOfFiniteType (r) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : QuasiCompact (r) := quasiCompact_of_compactSpace (r)
  let jr : CompactificationOf (Over.mk (r)) := IsCofiltered.nonempty.some
  obtain ⟨N,⟨integral⟩,card⟩ := vectorSpace_finiteStalks k Λ (P) unit jl m jr M
    (finite_globalSections_inverseImage_of_isConstructible Λ co)
  exact ⟨N,square_single_of_compact k m ψ B o j jr sum unit M N co integral,card⟩

end DimensionGrowth.Fourier
