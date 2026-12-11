/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierRelativeTower
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiEpimorphicTowerComparison
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityFiniteSheafMorphisms

/-! Comparison of the actual top compact cohomology diagram with the
closed phase diagram over a geometric base. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EndpointOrthogonality EllipticArtinSchreier Stacks.ArtinSchreier
open EtaleLinearHom EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImageSheafPullbackMonoidal hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option maxHeartbeats 140000
set_option synthInstance.maxHeartbeats 1800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L]
local notation "O" => ↥(characterOrder ι ψ)
local notation "Rₙ" n:arg => characterOrderLevel ι ψ n
local notation "χ" n:arg => orderTraceCharacterLevel ι ψ L n
local notation "qₙ" n:arg => Ideal.Quotient.mk ((Ideal.span ({(2:O)} : Set (O)))^n)
local notation "liftMod" T:arg => sheafCompose (Spec (CommRingCat.of T)).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))

/-- Over a Noetherian affine scheme there are only finitely many
endomorphisms of the actual phase sheaf at a fixed precision. -/
theorem orderPhaseDiagram_finiteEnd {A : Type} [CommRing A] [Nontrivial A] [Algebra L A]
    [IsNoetherian (Spec (.of A))] (r : A) (n : ℕ) :
    Finite ((orderTraceDiagram ι ψ L r).obj (op n) ⟶ (orderTraceDiagram ι ψ L r).obj (op n)) := by
  let X := Spec (CommRingCat.of A)
  let et := (finiteEtale_fibre L A r).1
  let G := characterSheaf r et (χ n)
  let F := (restrictCoeff X (qₙ n)).obj G
  have fin (x : genericPoints X) : Finite ↑((geometricStalks X (O) x.val).obj F) := by
    let s := geometricPoint x.val
    obtain ⟨φ,hφ⟩ := Spec.map_surjective s
    let Ω := SeparableClosure (X.residueField x.val)
    let f : A →+* Ω := φ.hom
    let : Algebra L Ω := (f.comp (algebraMap L A)).toAlgebra
    obtain ⟨z,hz⟩ := exists_root L Ω (f r)
    let res := ModuleCat.restrictScalars.{0} (qₙ n)
    have : PreservesLimitsOfSize.{0,1} res := (ModuleCat.extendRestrictScalarsAdj.{0,0,0} (qₙ n)).rightAdjoint_preservesLimits
    have : X.smallEtaleTopology.HasSheafCompose res :=
      ⟨fun T hT ↦ Presheaf.isSheaf_comp_of_isSheaf X.smallEtaleTopology T res hT⟩
    let e := ((Scheme.pointSmallEtale s).sheafFiberCompIso res).app G ≪≫
      res.mapIso ((pointStalkOfEq hφ G).symm ≪≫
        (characterStalkEvaluation r et (χ n) f (fun _ ↦ rfl) ⟨z,hz⟩).toModuleIso)
    exact Finite.of_equiv (Rₙ n) e.symm.toLinearEquiv.toEquiv
  exact finiteHom_toRestrictedLocalSystem (qₙ n) F G (characterSheaf_isLocallyLine r et (χ n)) fin fin

variable (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin L)).obj (cover L (Polynomial L) Polynomial.X))
    (j₀ : CompactificationOf (Over.mk (affineLineStructureMap L))) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra L Ω]
    (S : CommAlgCat.{0} L) (v : Ω →ₐ[L] S) (r : ℕ) (a : Fin r → S) (b : S)
local notation "A" => ↥(multiplierRing S r)
local notation "Z" => ↥(multiplierZeroRing r S a)
local notation "P" => multiplierLinearPhase r a b
local notation "b₀" => multiplierZeroMap r S a b
local notation "Y" => Spec (CommRingCat.of S)
local notation "π" => multiplierSpec (multiplierGround S r)
local notation "i" => multiplierSpec (multiplierZeroMap r S a)
local notation "D" t:arg => orderTraceDiagram ι ψ L t
local notation "H" j:arg => lowerShriekHomology (O) (π) j (2*r : ℕ)

include B o j₀ odd nt v in
private theorem multiplierOrderRelative_level [Nontrivial (A)] [Nontrivial (Z)]
    (j : CompactificationOf (Over.mk (π))) (n : ℕ) :
    Nonempty ((((D (P)) ⋙ liftMod (A)) ⋙ H j).obj (op n) ≅
      (((D (b₀)) ⋙ liftMod (Z)) ⋙ Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} (O) (i)).obj (op n)) := by
  let R := Rₙ n
  let q := qₙ n
  let G := 𝟙_ (EtaleModules.{0,0} R (Y))
  let g := multiplierSpec (V := CommAlgCat.of L Ω) v
  let AS := affineLineArtinSchreierSheaf L R (χ n) B o
  let M (T : CommAlgCat.{0} L) (x : T) := (etaleModuleInverseImage.{0,0} R (multiplierConstantMap (F := L) x)).obj AS
  let t := multiplierTopFactor ι ψ L n j₀
  have eq : Spec.algebraMap L S = g ≫ Spec.algebraMap L Ω := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ (v.commutes x).symm))
  let tw : (etaleModuleInverseImage.{0,0} R (Spec.algebraMap L S)).obj t ≅ G :=
    eqToIso (congrArg (fun f ↦ (etaleModuleInverseImage.{0,0} R f).obj t) eq) ≪≫
      (etaleModuleInverseImageCompIso R g _).app t ≪≫
      (etaleModuleInverseImage.{0,0} R g).mapIso (multiplierTop_orientedUnit ι ψ L Ω j₀ odd n) ≪≫
      (Functor.Monoidal.εIso (etaleModuleInverseImage.{0,0} R g)).symm
  obtain ⟨px⟩ := multiplierPhaseCharacterIso (χ n) B o (P) (Stacks.ArtinSchreier.etale_ring L (P))
  obtain ⟨pz⟩ := multiplierPhaseCharacterIso (χ n) B o (b₀) (Stacks.ArtinSchreier.etale_ring L (b₀))
  let eX := px ≪≫ (λ_ (M (multiplierRing S r) (P))).symm ≪≫
    ((Functor.Monoidal.εIso (etaleModuleInverseImage.{0,0} R (π))) ⊗ᵢ Iso.refl _)
  let eZ := (((etaleModuleInverseImage.{0,0} R (i)).mapIso (multiplierTopTwistIso tw r G) ≪≫
    (Functor.Monoidal.εIso (etaleModuleInverseImage.{0,0} R (i))).symm) ⊗ᵢ Iso.refl (M (multiplierZeroRing r S a) (b₀))) ≪≫
    (λ_ _ ) ≪≫ pz.symm
  obtain ⟨e⟩ := multiplierSystem_fromClosed ι ψ L n B o j₀ odd nt S r a b G
    (isLocallyFreeEtaleModule_tensorUnit R _) j
  let Htop := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} R (Y)) (2*(r:ℤ))
  let c := (lowerShriekHomologyIsoSingle R (π) j (2*(r:ℤ))).app _ ≪≫
    (multiplierCompactDegree R (π) j (2*(r:ℤ))).mapIso eX ≪≫ Htop.mapIso e ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (2*(r:ℤ))).app _ ≪≫
    (Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} R (i)).mapIso eZ
  have deg : ((2*r : ℕ) : ℤ) = 2*(r:ℤ) := by omega
  let x := projectMultiplierPhase (χ n) (P)
  let comparison := (lowerShriekHomologyRestrictScalarsIso q (π) j (2*r)).app x
  refine ⟨comparison ≪≫ (etaleModuleRestrictScalars q (Y)).mapIso ?_ ≪≫
    (etaleModuleDirectImageRestrictScalars q (i)).app (projectMultiplierPhase (χ n) (b₀))⟩
  change (lowerShriekHomology R (π) j ((2*r : ℕ) : ℤ)).obj x ≅
    (Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} R (i)).obj (projectMultiplierPhase (χ n) (b₀))
  rw [deg]
  exact c

include B o j₀ odd nt v in
/-- On a geometric affine parameter scheme with nonempty Noetherian common
zero locus, relative additive multiplier elimination respects all of the
project's original precision maps. -/
@[no_expose] def multiplierOrderRelative_towerIso [Nontrivial (A)] [Nontrivial (Z)]
    [IsNoetherian (Spec (.of (Z)))] (j : CompactificationOf (Over.mk (π))) :
    ((D (P)) ⋙ liftMod (A)) ⋙ H j ≅
      ((D (b₀)) ⋙ liftMod (Z)) ⋙ Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} (O) (i) := by
  have : IsClosedImmersion (i) := IsClosedImmersion.spec_of_surjective _ (multiplierZeroMap_surjective r S a)
  let F := liftMod (Z)
  let I := Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} (O) (i)
  have : PreservesFiniteColimits F := liftModuleFiniteColimits (O) _
  have : F.Additive := ⟨by intros; rfl⟩
  have : PreservesFiniteColimits I := ((exactFunctor_iff _).mp (etaleModuleDirectImage_exact_of_isIntegralHom (O) (i))).2
  apply precisionTowerIso_of_epi _ _ (fun n ↦ 2^n)
  · exact multiplierOrderRelative_top_epi ι ψ L B o j₀ odd nt S r a b j
  · intro n
    exact scalarQuotient_map (scalarQuotient_map (orderPhaseDiagram_scalarQuotient ι ψ L odd (b₀) n) F) I
  · intro n
    let T := (D (b₀)).obj (op n)
    have : Finite (T ⟶ T) := orderPhaseDiagram_finiteEnd ι ψ L (b₀) n
    let ff := (Functor.FullyFaithful.ofFullyFaithful F).comp
      (etaleModuleDirectImageFullyFaithful.{0,0} (O) (i))
    exact Finite.of_equiv (T ⟶ T) (ff.homEquiv : (T ⟶ T) ≃ _)
  · exact multiplierOrderRelative_level ι ψ L B o j₀ odd nt Ω S v r a b j

end DimensionGrowth.BettiPhaseGraph
