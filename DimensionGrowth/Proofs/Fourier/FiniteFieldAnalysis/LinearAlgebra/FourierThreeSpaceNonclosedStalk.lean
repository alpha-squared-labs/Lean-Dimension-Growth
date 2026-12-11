/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierPlaneStrictCoefficientField
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierThreeSpaceLeray
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyMilnorCohomology

/-! Vanishing of the third coordinate-projection image at every nonclosed
point of the affine plane. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Opposite
namespace DimensionGrowth
open EtaleBaseChange EtaleNearbyCycles EtaleCompactSections Stacks.EtaleCohomology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

section Coordinates
variable (k : Type) [Field k] [NeZero (2 : k)] (d : ℕ) {R : Type} [CommRing R]
local notation "A" => MvPolynomial (Fin d) k
local notation "V" => Spec (.of (Polynomial (MvPolynomial (Fin d) k)))
local notation "S" => Spec (.of (MvPolynomial (Fin d) k))
local notation "π" => Spec.map (CommRingCat.ofHom (Polynomial.C : (A) →+* Polynomial (A)))
local notation "M" => ModuleCat.{0} R
local notation:max "sec" Z:arg => (sheafSections (Scheme.smallEtaleTopology Z) M).obj (op (baseObject Z))

/-- Over a centre with at least t algebraically independent parameters, the
coordinate projection has no direct-image stalks above d-t+1, provided the
geometric affine bound is known in that dimension. -/
theorem fourierAffineCoordinates_projectionStalk (b t : ℕ) (geom : FourierGeometricAffineBound (b+1)) (total : d = b+t) (s : GeometricPoint (S))
    (tr : ↑t ≤ Algebra.trdeg k ((A) ⧸ (s.hom (IsLocalRing.closedPoint s.residueField)).asIdeal))
    (F : Sheaf (V).smallEtaleTopology M) (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : b+1 < q) :
    IsZero ((Scheme.pointSmallEtale s.hom).sheafFiber.obj (((push (π) R).rightDerived q).obj F)) := by
  let B := BigEtaleSite.containing (S)
  have inc := BigEtaleSite.contains_containing (S)
  let O := ↥(etaleLocalRing B (S) inc s)
  let σ := strictHenselizationToBase B (S) inc s
  let θ := (Spec.preimage σ).hom
  obtain ⟨L,fld,sep,two,base,loc,compat,dim⟩ := fourierAffineCoordinates_strictPolynomialField k d B inc s b t total tr
  let : Algebra (A) O := θ.toAlgebra
  let : Algebra k O := (θ.comp (algebraMap k (A))).toAlgebra
  have : IsScalarTower k (A) O := .of_algebraMap_eq' rfl
  have : IsScalarTower k L O := .of_algebraMap_eq' compat.symm
  have : IsScalarTower k L O[X] := .of_algebraMap_eq fun x ↦ congrArg Polynomial.C (IsScalarTower.algebraMap_apply k L O x)
  let u : (A)[X] →ₐ[k] O[X] :=
    { toRingHom := Polynomial.mapRingHom θ
      commutes' := fun x ↦ by change Polynomial.map θ (C _) = C _; rw [map_C]; rfl }
  let m := Spec.map (CommRingCat.ofHom u.toRingHom)
  have square : IsPullback (Spec.algebraMap O O[X]) m σ (π) := by
    rw [← Spec.map_preimage σ]
    apply IsPullback.flip
    apply isPullback_SpecMap_of_isPushout
    exact CommRingCat.isPushout_iff_isPushout.mpr (inferInstance : Algebra.IsPushout (A) (A)[X] O O[X])
  let fibre := ((Over.pullback (π)).mapCone (chartOverCone s.hom)).pt
  let e : fibre ≅ Over.mk m := strictFibreOverIso B (S) inc s (π) ≪≫
    (Over.isoMk square.isoPullback square.isoPullback_hom_snd).symm
  let i := (Over.forget (V)).mapIso e.symm
  let H := (arithmeticPullback m M).obj F
  let G := (sheafCompose (V).smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}).obj (underlyingAbelian F)
  let forgetAb := sheafCompose (V).smallEtaleTopology (forget₂ M AddCommGrpCat.{0})
  let liftAb := sheafCompose (V).smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}
  have vanish := fourierAffineSubalgebra_geometricPullback L O[X] geom u dim G a q
    (coefficientAnnihilator_map liftAb (coefficientAnnihilator_map forgetAb ann)) high
  let pull := strictCoefficientPullback m F
  have lifted := ((Sheaf.functorH.{1} _ q).mapIso pull).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.2 vanish
  have small := (EtaleSiteComparison.smallEtaleClassLift (underlyingAbelian H) q).toEquiv.subsingleton_congr.2 lifted
  have hzero : IsZero (((sec (Spec (.of O[X]))).rightDerived q).obj H) :=
    ModuleCat.isZero_iff_subsingleton.mpr (EndpointOrthogonality.geometricModuleDerivedSections H q).addCommGroupIsoToAddEquiv.injective.subsingleton
  have comm : i.hom ≫ fibre.hom = m := Over.w e.inv
  let h := ((arithmeticPullbackComp M i.hom fibre.hom).app F).symm ≪≫
    eqToIso (congrArg (fun w ↦ (arithmeticPullback w M).obj F) comm)
  exact hzero.of_iso (strictFibre_qcqsHigherStalk s.hom (π) F q ≪≫
    globalSectionsIsoPullback i _ q ≪≫ ((sec (Spec (.of O[X]))).rightDerived q).mapIso h)

/-- Finite direct image is exact, so the same nonclosed stalk vanishing
holds for any finite model before coordinate projection. -/
theorem fourierAffineCoordinates_finiteProjectionStalk (b t : ℕ) (geom : FourierGeometricAffineBound (b+1)) (total : d = b+t) {T : Scheme.{0}} (p : T ⟶ (V)) [IsFinite p]
    (x : (S)) (tr : ↑t ≤ Algebra.trdeg k ((A) ⧸ x.asIdeal)) (F : Sheaf T.smallEtaleTopology M)
    (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : b+1 < q) :
    IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj (((push (p ≫ (π)) R).rightDerived q).obj F)) := by
  let K := SeparableClosure ((S).residueField x)
  let a₀ := Spec.algebraMap K (AlgebraicClosure K)
  let s : GeometricPoint (S) := ⟨AlgebraicClosure K, a₀ ≫ geometricPoint x⟩
  have centre : s.hom (IsLocalRing.closedPoint s.residueField) = x := by
    change geometricPoint x (a₀ _) = x
    rw [Subsingleton.elim (a₀ _) default,geometricPoint_image]
  let c := (EndpointOrthogonality.finiteParameterHigherPush (p := (π)) (a := p) (q := p ≫ (π)) (s := 𝟙 _)
    R (Category.comp_id _).symm q).app F
  let stalk := (Scheme.pointSmallEtale (geometricPoint x)).sheafFiber («A» := M)
  have van := fourierAffineCoordinates_projectionStalk k d b t geom total s (centre.symm ▸ tr) ((push p R).obj F)
    a q (coefficientAnnihilator_map (push p R) ann) high
  have small := (geometricStalk_zero_iff_extension (geometricPoint x) a₀ _).mpr van
  exact (small.of_iso (stalk.mapIso c.symm)).of_iso (stalk.mapIso ((Functor.sheafPushforwardContinuousId' (EndpointOrthogonality.thickeningSiteId _) M _).app _).symm)

end Coordinates

variable (k : Type) [Field k] [NeZero (2 : k)] {R : Type} [CommRing R]
local notation "A" => MvPolynomial (Fin 2) k
local notation "V" => Spec (.of (Polynomial (MvPolynomial (Fin 2) k)))
local notation "S" => Spec (.of (MvPolynomial (Fin 2) k))
local notation "π" => Spec.map (CommRingCat.ofHom (Polynomial.C : (A) →+* Polynomial (A)))
local notation "M" => ModuleCat.{0} R
local notation:max "sec" Z:arg => (sheafSections (Scheme.smallEtaleTopology Z) M).obj (op (baseObject Z))

/-- At a geometric point with nonclosed centre, every direct image of
degree greater than two of a fixed binary-power sheaf vanishes. -/
theorem fourierThreeSpace_nonclosedProjectionStalk (s : GeometricPoint (S))
    (nc : ¬ IsClosed ({s.hom (IsLocalRing.closedPoint s.residueField)} : Set (S)))
    (F : Sheaf (V).smallEtaleTopology M) (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : 2 < q) :
    IsZero ((Scheme.pointSmallEtale s.hom).sheafFiber.obj (((push (π) R).rightDerived q).obj F)) :=
  fourierAffineCoordinates_projectionStalk k 2 1 1 fourierGeometricAffineBound_two rfl s
    (fourierNonclosed_quotientTranscendence _ nc) F a q ann high

/-- Finite direct image is exact, so the same nonclosed stalk vanishing
holds for a finite model of three-space before coordinate projection. -/
theorem fourierThreeSpace_finiteNonclosedStalk {T : Scheme.{0}} (p : T ⟶ (V)) [IsFinite p]
    (x : (S)) (nc : ¬ IsClosed ({x} : Set (S))) (F : Sheaf T.smallEtaleTopology M)
    (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : 2 < q) :
    IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj (((push (p ≫ (π)) R).rightDerived q).obj F)) :=
  fourierAffineCoordinates_finiteProjectionStalk k 2 1 1 fourierGeometricAffineBound_two rfl p x
    (fourierNonclosed_quotientTranscendence _ nc) F a q ann high

/-- The ordinary critical constant group of a finite surjective model of affine
three-space is zero over every algebraically closed field of characteristic
different from two. -/
theorem fourierThreeSpace_constantCritical [IsAlgClosed k] : FourierFiniteModelConstantCritical k 3 := by
  apply fourierThreeSpace_constantCritical_of_nonclosedThird k
  intro T p _ _ x nc
  apply fourierThreeSpace_finiteNonclosedStalk k p x nc _ 1 3 _ (by decide)
  simpa only [pow_one] using coefficientAnnihilator_of_ring _ (ZMod.natCast_self 2)

/-- The ordinary affine bound for every binary-power abelian sheaf on
three-space, including sheaves with no constructibility hypothesis. -/
theorem fourierAffineThreeSpace_binaryPowerBound [IsAlgClosed k] (a : ℕ) :
    FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin 3) k))) (2^a) 3 :=
  ((fourierAffineBinaryBound_iff_finiteModelConstant k 2 (fourierAffinePlane_binaryBound k)).2
    (fourierThreeSpace_constantCritical k)).pow a

/-- All fixed binary-power abelian sheaves on finite-type affine schemes of
dimension at most three over a separably closed field of characteristic
different from two have vanishing cohomology above degree three. -/
theorem fourierAffineThreefold_binaryPowerBound {K : Type} [Field K] [IsSepClosed K] [NeZero (2 : K)]
    {Y : Scheme.{0}} [IsAffine Y] (p : Y ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    (dim : topologicalKrullDim Y ≤ 3) (a : ℕ) : FourierAnnihilatorBound Y (2^a) 3 := by
  let L := AlgebraicClosure K
  let g := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have : UniversalHomeomorphism (pullback.fst p g) :=
    ⟨MorphismProperty.pullback_fst p g (universalHomeomorphism_specMap_algebraMap K L).universally_isHomeomorph⟩
  have : NeZero (2 : L) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap K L)).mpr (NeZero.ne (2 : K))⟩
  have : IsAffineHom p := inferInstance
  have : IsAffine (pullback p g) := isAffine_of_isAffineHom (pullback.snd p g)
  have eq := IsHomeomorph.topologicalKrullDim_eq _ (isHomeomorph_pullbackFst_specMap_algebraMap K L p)
  apply FourierAnnihilatorBound.of_universalHomeomorphism (pullback.fst p g)
  exact fourierAffineAnnihilatorBound_of_oneSpace (2^a) 3 (fourierAffineThreeSpace_binaryPowerBound L a)
    (pullback.snd p g) (eq.le.trans dim)

/-- The corresponding ordinary bound on a qcqs scheme of dimension at most
three over this field is six. -/
theorem fourierThreefold_binaryPowerBound {K : Type} [Field K] [IsSepClosed K] [NeZero (2 : K)]
    {Y : Scheme.{0}} [CompactSpace Y] [QuasiSeparatedSpace Y] (p : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType p] (dim : topologicalKrullDim Y ≤ 3) (a : ℕ) : FourierAnnihilatorBound Y (2^a) 6 := by
  apply FourierAnnihilatorBound.of_affineOpens (2^a) 3 3 dim
  intro U aff
  have : IsAffine U.toScheme := aff
  exact fourierAffineThreefold_binaryPowerBound (U.ι ≫ p) (U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans dim) a

/-- On a proper compactification of dimension at most three the compact
cohomology of every abelian sheaf of fixed binary-power exponent vanishes
strictly above degree six. -/
theorem fourierThreefold_compactVanishing {K : Type} [Field K] [IsSepClosed K] [NeZero (2 : K)]
    {Y U : Scheme.{0}} (p : Y ⟶ Spec (.of K)) [IsProper p] (dim : topologicalKrullDim Y ≤ 3)
    (j : U ⟶ Y) [IsOpenImmersion j] (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{1})
    (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : 6 < q) :
    Subsingleton (Sheaf.H.{1} ((Stacks.EtaleCohomology.extensionByZero.{0,0} j).obj F) q) := by
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian Y := { __ := LocallyOfFiniteType.isLocallyNoetherian p }
  let J := Stacks.EtaleCohomology.extensionByZero.{0,0} j
  have : J.Additive := inferInstanceAs (Stacks.EtaleCohomology.extensionByZero.{0,0} j).Additive
  exact fourierThreefold_binaryPowerBound p dim a (J.obj F) (coefficientAnnihilator_map J ann) q high

/-- For `Claim.fourierSupport` the ordinary finite-model tests start in dimension four, and
the compact top-degree tests start in dimension two. -/
theorem geometricRanks_fourierSupport_of_fourDimensionalFiniteModels (E : EtaleData)
    (ι : EllipticArtinSchreier.Coeff →+* ℂ)
    (fourier : Claim.perverseFourierInput (E.withGeometricRanks ι))
    (ordinary : ∀ (K : Type) [Field K] [Fintype K], ringChar K ≠ 2 →
      ∀ e, FourierFiniteModelConstantCritical (Alg K) (e+4))
    (top : ∀ (K : Type) [Field K] [Fintype K], ringChar K ≠ 2 →
      ∀ e, FourierFiniteEtaleAffineBinaryBound (Alg K) (e+2)) :
    Claim.fourierSupport (E.withGeometricRanks ι) := by
  apply geometricRanks_fourierSupport_of_higherFiniteModels E ι fourier _ top
  intro K _ _ odd e
  cases e with
  | zero =>
    have : NeZero (2 : Alg K) := ⟨by simpa only [map_ofNat] using
      (map_ne_zero (algebraMap K (Alg K))).mpr (Ring.two_ne_zero odd)⟩
    intro Y p _ _
    exact fourierThreeSpace_constantCritical (Alg K) p
  | succ n => exact ordinary K odd n

end DimensionGrowth
