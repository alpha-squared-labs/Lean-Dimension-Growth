/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksProjectiveLineThird
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DelignePunctureStalks
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHigherPushAffineGerms
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictQcqsRefinement
public import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineFiniteType

/-! In the plane test it suffices to bound the third ordinary direct image of
the constant binary sheaf on finite covers of the compactified relative line.
Finite extension across the open is Stacks 0CNY. Excision uses the section at infinity. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable (k : Type) [Field k]
local notation "A" => Polynomial k
local notation "B" => Polynomial (Polynomial k)
local notation "π" => Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* B))
local notation "j" => projectiveLineXChart A
local notation "P₁" => projectiveLine A
local notation "g" => (projectiveLine A ↘ Spec (CommRingCat.of (Polynomial k)))
local notation "e₀" => Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : A)))
local notation "s∞" => ((e₀) ≫ (projectiveLineYChart A))
local notation "M" => ModuleCat.{0} (ZMod 2)
local notation "N" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation:max "L" T:arg => (constantSheaf (Scheme.smallEtaleTopology T) M).obj (N)
local notation "pf" f:arg => push f (ZMod 2)

theorem fourierProjectiveLine_noetherian : IsNoetherian (P₁) := by
  let C := (projectiveLineGluingData A).openCover
  have : Finite C.I₀ := inferInstanceAs (Finite (ULift Bool))
  have (i : C.I₀) : IsAffine (C.X i) := inferInstanceAs (IsAffine (Spec (.of B)))
  apply (isNoetherian_iff_of_finite_affine_openCover (𝒰 := C)).mpr
  intro i
  change IsNoetherianRing Γ(Spec (.of B), ⊤)
  exact isNoetherianRing_of_ringEquiv B (Scheme.ΓSpecIso (.of B)).symm.commRingCatIsoToRingEquiv

/-- Any finite surjection to the affine chart extends over the compactified relative line. -/
theorem fourierPlane_finiteProjectiveModel {T : Scheme.{0}} (p : T ⟶ Spec (.of B))
    [IsFinite p] [Surjective p] :
    ∃ (V : Scheme.{0}) (t : V ⟶ (P₁)) (i : T ⟶ V), IsFinite t ∧ Surjective t ∧ IsPullback i p t (j) := by
  have := fourierProjectiveLine_noetherian k
  let e := (j).isoOpensRange
  have compact : IsCompact ((j).opensRange : Set (P₁)) := isCompact_range (j).continuous
  obtain ⟨V,t,fin,surj,a,ha⟩ := Stacks.FiniteFactorization.exists_finite_surjective_extension
    (j).opensRange compact (p ≫ e.hom)
  let i := a.inv ≫ pullback.fst t (j).opensRange.ι
  refine ⟨V,t,i,fin,surj,(IsPullback.of_hasPullback t (j).opensRange.ι).of_iso a (Iso.refl _) e.symm (Iso.refl _)
    (by simp [i]) ?_ (by simp) (by simp [e])⟩
  simpa [Category.assoc] using congrArg (· ≫ e.inv) ha.symm

/-- In degrees at least two the proper projection identifies two ambient
sheaves with isomorphic restrictions to the affine chart. -/
@[no_expose] def fourierProjectiveLine_higherIsoOfRestriction {R : Type} [CommRing R]
    (F H : Sheaf (P₁).smallEtaleTopology (ModuleCat.{0} R))
    (e : (arithmeticPullback (j) _).obj F ≅ (arithmeticPullback (j) _).obj H) (d : ℕ) :
    (((push (g) R).rightDerived (d+2)).obj F) ≅ (((push (g) R).rightDerived (d+2)).obj H) := by
  have := fourierInfinitySection_closed k
  have : IsFinite ((s∞) ≫ (g)) := by rw [fourierInfinitySection_projection]; infer_instance
  have cover (z : P₁) (hz : z ∉ Set.range (s∞)) : z ∈ Set.range (j) := by
    rwa [fourierInfinitySection_range,Set.notMem_compl_iff] at hz
  let D := (push (g) R).rightDerived (d+2)
  exact (EndpointOrthogonality.finiteBoundary_relativeCompactHigher (g) (j) (s∞) cover F d).symm ≪≫
    D.mapIso ((extensionByZero (j) R).mapIso e) ≪≫ EndpointOrthogonality.finiteBoundary_relativeCompactHigher (g) (j) (s∞) cover H d

/-- Degree three on the compactification with the open direct image of the
permutation coefficient is degree three with constant coefficients on a finite model. -/
theorem fourierPlane_exists_finiteProperComparison {T : Scheme.{0}} (p : T ⟶ Spec (.of B))
    [IsFinite p] [Surjective p] :
    ∃ (V : Scheme.{0}) (t : V ⟶ (P₁)) (_ : IsFinite t) (_ : Surjective t),
      Nonempty ((((pf (g)).rightDerived 3).obj ((pf (j)).obj ((pf p).obj (L T)))) ≅
        (((pf (t ≫ (g))).rightDerived 3).obj (L V))) := by
  obtain ⟨V,t,i,fin,surj,sq⟩ := fourierPlane_finiteProjectiveModel k p
  let F := (pf p).obj (L T)
  let H := (pf t).obj (L V)
  have : IsOpenImmersion i := MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  let e := (EndpointOrthogonality.etaleParameterPushIso (ZMod 2) sq.flip).app (L V) ≪≫
    (pf p).mapIso (arithmeticPullbackConstant M i (N))
  let c := (EndpointOrthogonality.finiteParameterHigherPush (p := (g)) (a := t) (q := t ≫ (g)) (s := 𝟙 _)
    (ZMod 2) (Category.comp_id _).symm 3).app (L V)
  let u := (Functor.sheafPushforwardContinuousId' (EndpointOrthogonality.thickeningSiteId _) M _).app
    (((pf (t ≫ (g))).rightDerived 3).obj (L V))
  exact ⟨V,t,fin,surj,⟨fourierProjectiveLine_higherIsoOfRestriction k ((pf (j)).obj F) H
    (Deligne.restrictOpenDirectImage (j) F ≪≫ e.symm) 1 ≪≫ c ≪≫ u⟩⟩

/-- The projection of a finite model is proper, with every scheme-theoretic fibre of dimension at most one. -/
theorem fourierFiniteProperModel_geometry {V : Scheme.{0}} (t : V ⟶ (P₁)) [IsFinite t] :
    IsProper (t ≫ (g)) ∧ ∀ z : Spec (.of A), topologicalKrullDim ((t ≫ (g)).fiber z) ≤ 1 := by
  refine ⟨inferInstance, ?_⟩
  intro z
  let u := (Spec (.of A)).fromSpecResidueField z
  let c := pullbackRightPullbackFstIso (g) u t
  let v := pullback.snd t (pullback.fst (g) u)
  have : IsFinite v := MorphismProperty.pullback_snd _ _ (inferInstanceAs (IsFinite t))
  exact (quasiFinite_dimension_le (c.inv ≫ v)).trans (fourierProjectiveLine_fieldFibreDimension k u)

/-- Every geometric fibre of a finite model is itself finite over a geometric
projective line. The binary-power bound holds on its whole small étale site. -/
theorem fourierFiniteProperModel_geometricFibreBound {V : Scheme.{0}} (t : V ⟶ (P₁)) [IsFinite t]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] [NeZero (2 : Ω)] (u : Spec (.of Ω) ⟶ Spec (.of A)) (a : ℕ) :
    FourierAnnihilatorBound (pullback (t ≫ (g)) u) (2^a) 2 := by
  let c := pullbackRightPullbackFstIso (g) u t
  let v := pullback.snd t (pullback.fst (g) u)
  have : IsFinite v := MorphismProperty.pullback_snd _ _ (inferInstanceAs (IsFinite t))
  exact (fourierProjectiveLine_geometricFibreBound k u a).finite (c.inv ≫ v)


/-- At a point over the generic point of the parameter line, the strict
localization is a separably closed field. Finite models over the projective
line therefore have ordinary cohomological dimension at most two there. -/
theorem fourierFiniteProperModel_strictGenericBound [NeZero (2 : k)]
    {V : Scheme.{0}} (t : V ⟶ (P₁)) [IsFinite t] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of A)) (gen : s default = genericPoint (Spec (.of A))) (a : ℕ) :
    FourierAnnihilatorBound (strictFibreCone s (t ≫ (g))).pt (2^a) 2 := by
  let E := etaleCartierRingGerm s
  let : Field E := (fourierGenericGeometricGerm_isField s gen).toField
  have : IsSepClosed E := fourierGenericGeometricGerm_isSepClosed s gen
  let u : Spec (.of E) ⟶ Spec (.of A) := (chartOverCone s).pt.hom
  let φ := (Spec.preimage (u ≫ Spec.algebraMap k A)).hom
  have : NeZero (2 : E) := ⟨fun eq ↦ NeZero.ne (2 : k)
    (φ.injective (by simpa only [map_ofNat, map_zero] using eq))⟩
  exact (fourierFiniteProperModel_geometricFibreBound k t u a).finite (pullbackSymmetry u (t ≫ (g))).hom

/-- Each binary-power torsion class above degree two on an étale
neighbourhood of the proper model over the generic point dies after a
pointed refinement. The coefficients may be defined on that neighbourhood. -/
theorem fourierFiniteProperModel_genericRefinement [NeZero (2 : k)]
    {V : Scheme.{0}} (t : V ⟶ (P₁)) [IsFinite t] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of A)) (gen : s default = genericPoint (Spec (.of A)))
    (i : smallPointedChart s)
    (F : Sheaf ((strictFibreDiagram s (t ≫ (g))).obj i).smallEtaleTopology AddCommGrpCat.{1})
    (a : ℕ) (ann : 2^a • 𝟙 F = 0) (q : ℕ) (high : 2 < q) (x : Sheaf.H.{1} F q) :
    ∃ (i' : smallPointedChart s) (v : i' ⟶ i),
      Stacks.EtaleCohomology.etaleCohomologyRestrictionMap.{0,0,1}
        ((strictFibreDiagram s (t ≫ (g))).map v) F q x = 0 := by
  let P := Stacks.EtaleCohomology.etaleAbelianInverseImage.{0,0} ((strictFibreCone s (t ≫ (g))).π.app i)
  have : P.Additive := Stacks.EtaleCohomology.etaleAbelianInverseImage_additive.{0,0} _
  have van := fourierFiniteProperModel_strictGenericBound k t s gen a (P.obj F) (coefficientAnnihilator_map P ann) q high
  exact (strictFibre_restriction_zero_iff s (t ≫ (g)) i F q x).mp (van.elim _ _)

/-- The actual proper base-change target for the constant binary sheaf on
every finite model vanishes in degree three. -/
theorem fourierFiniteProperModel_thirdTarget {V : Scheme.{0}} (t : V ⟶ (P₁)) [IsFinite t]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] [NeZero (2 : Ω)] (u : Spec (.of Ω) ⟶ Spec (.of A)) :
    let W := pullback (t ≫ (g)) u
    let H := (arithmeticPullback (pullback.fst (t ≫ (g)) u) M).obj (L V)
    IsZero ((((sheafSections W.smallEtaleTopology M).obj (Opposite.op (baseObject W))).rightDerived 3).obj H) := by
  let H := (arithmeticPullback (pullback.fst (t ≫ (g)) u) M).obj (L V)
  have bound := fourierFiniteProperModel_geometricFibreBound k t u 1
  have van := fourierModuleCohomology_zero_of_annihilator H (m := 2) (d := 2) (by simpa using bound)
    (coefficientAnnihilator_of_ring H (ZMod.natCast_self 2)) (q := 3) (by decide)
  exact ModuleCat.isZero_iff_subsingleton.mpr (EndpointOrthogonality.geometricModuleDerivedSections H 3).addCommGroupIsoToAddEquiv.injective.subsingleton

/-- Positive-degree Leray vanishing can be tested after an exact functor,
including a single geometric stalk. -/
theorem fourierCompositeCohomology_zero_after_exact {C D E H : Type*}
    [Category* C] [Category* D] [Category* E] [Category* H]
    [Abelian C] [Abelian D] [Abelian E] [Abelian H] [EnoughInjectives C] [EnoughInjectives D]
    (S : C ⥤ D) (T : D ⥤ E) (U : E ⥤ H) [S.Additive] [T.Additive] [U.Additive]
    [S.PreservesInjectiveObjects] [U.PreservesHomology] (F : C) (n : ℕ)
    (h : ∀ q ≤ n, IsZero (U.obj ((T.rightDerived (n-q)).obj ((S.rightDerived q).obj F)))) :
    IsZero (U.obj (((S ⋙ T).rightDerived n).obj F)) := by
  apply IsZero.of_iso _ ((exactPostcomp (S ⋙ T) U _ (Functor.associator S T U) n).app F)
  apply fourierCompositeCohomology_zero S (T ⋙ U) F n
  intro q hq
  exact (h q hq).of_iso ((exactPostcomp T U _ (Iso.refl _) (n-q)).app _).symm

variable [IsAlgClosed k] [NeZero (2 : k)]

/-- At a single geometric point, degree three of the affine projection is
controlled by the degree-three stalk on the compactification. -/
theorem fourierPlane_thirdStalk_of_properStalk (F : Sheaf (Spec (.of B)).smallEtaleTopology M)
    (z : Spec (.of A)) (properStalk : IsZero ((Scheme.pointSmallEtale (geometricPoint z)).sheafFiber.obj
      (((pf (g)).rightDerived 3).obj ((pf (j)).obj F)))) :
    IsZero ((Scheme.pointSmallEtale (geometricPoint z)).sheafFiber.obj (((pf (π)).rightDerived 3).obj F)) := by
  let Φ : Sheaf (Spec (.of A)).smallEtaleTopology M ⥤ M := (Scheme.pointSmallEtale (geometricPoint z)).sheafFiber
  have : Φ.Additive := Φ.additive_of_preserves_binary_products
  have := EtaleNearbyCycles.pullback_finiteLimits (R := ZMod 2) (j)
  have : (pf (j)).PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((etaleBaseChange (j)).sheafAdjunctionContinuous M _ _)
  let e := EndpointOrthogonality.thickeningPushComp (ZMod 2) (j) (g) (π) (projectiveLineXChart_comp_structureMorphism A)
  apply IsZero.of_iso _ (Φ.mapIso ((Functor.rightDerivedIsoOfNatIso e 3).app F)).symm
  apply fourierCompositeCohomology_zero_after_exact (pf (j)) (pf (g)) Φ F 3
  intro r hr
  interval_cases r
  · exact properStalk.of_iso (Φ.mapIso (((pf (g)).rightDerived 3).mapIso ((pf (j)).rightDerivedZeroIsoSelf.app F)))
  · exact Φ.map_isZero (fourierInfinitySection_higherAcyclic k F 0 1)
  · exact Φ.map_isZero (fourierInfinitySection_higherAcyclic k F 1 0)
  · have ann : 2^1 • 𝟙 F = 0 := by simpa using coefficientAnnihilator_of_ring F (ZMod.natCast_self 2)
    exact Φ.map_isZero (((pf (g)).map_isZero (fourierProjectiveLine_openHigher_zero k F 1 3 ann (by decide))).of_iso
      ((pf (g)).rightDerivedZeroIsoSelf.app _))

/-- In dimension two the remaining comparisons are restricted to closed points,
constant binary coefficients, and degree three on finite projective-line models. -/
def FourierPlaneClosedFiniteProperInjective : Prop :=
  ∀ {V : Scheme.{0}} (t : V ⟶ (P₁)) [IsFinite t] [Surjective t] (z : Spec (.of A)),
    IsClosed ({z} : Set (Spec (.of A))) → Mono (stalkToFibre (t ≫ (g)) (L V) (geometricPoint z) 3)

omit [IsAlgClosed k] in
/-- The closed-point test amounts to killing each degree-three class by refining
its pointed affine étale neighbourhood on the base. The objects on the model
itself can be proper, and need not admit a single affine chart. -/
theorem fourierPlane_closedFiniteProperInjective_iff_refinements :
    FourierPlaneClosedFiniteProperInjective k ↔
    ∀ {V : Scheme.{0}} (t : V ⟶ (P₁)) [IsFinite t] [Surjective t] (z : Spec (.of A)),
      IsClosed ({z} : Set (Spec (.of A))) →
        let U := chartEtaleDiagram (geometricPoint z) ⋙ etaleBaseChange (t ≫ (g))
        let H := sheafSections V.smallEtaleTopology M
        ∀ (i : smallPointedChart (geometricPoint z)) (x : (((H.obj (.op (U.obj i))).rightDerived 3).obj (L V))),
          ∃ (i' : _) (v : i' ⟶ i), (((H.map (U.map v).op).rightDerived 3).app (L V)) x = 0 := by
  constructor
  · intro mono V t _ _ z closed
    let u := geometricPoint (S := Spec (CommRingCat.of A)) z
    let φ := (Spec.preimage (u ≫ Spec.algebraMap k A)).hom
    have : NeZero (2 : SeparableClosure ((Spec (CommRingCat.of A)).residueField z)) :=
      ⟨fun e ↦ NeZero.ne (2 : k) (φ.injective (by simpa only [map_ofNat,map_zero] using e))⟩
    have := mono t z closed
    exact (higherPush_isZero_iff_etaleRestrictions (t ≫ (g)) (L V) u 3).mp
      (IsZero.of_mono (stalkToFibre (t ≫ (g)) (L V) u 3) (fourierFiniteProperModel_thirdTarget k t u))
  · intro kill V t _ _ z closed
    have zero := (higherPush_isZero_iff_etaleRestrictions (t ≫ (g)) (L V) (geometricPoint z) 3).mpr (kill t z closed)
    exact ⟨fun _ _ _ ↦ zero.eq_of_tgt _ _⟩

theorem fourierPlane_closedStrictThird_of_closedFiniteProperInjective (h : FourierPlaneClosedFiniteProperInjective k) :
    FourierPlaneClosedStrictThird k := by
  intro T p _ _ x closed
  have : IsAffine T := isAffine_of_isAffineHom p
  let Φ : Sheaf (Spec (.of A)).smallEtaleTopology M ⥤ M := (Scheme.pointSmallEtale (geometricPoint x)).sheafFiber
  let r := p ≫ (π)
  let F := (pf p).obj (L T)
  obtain ⟨V,t,_,_,⟨e⟩⟩ := fourierPlane_exists_finiteProperComparison k p
  let u := geometricPoint (S := Spec (CommRingCat.of A)) x
  let φ₀ := (Spec.preimage (u ≫ Spec.algebraMap k A)).hom
  have : NeZero (2 : SeparableClosure ((Spec (CommRingCat.of A)).residueField x)) :=
    ⟨fun eq ↦ NeZero.ne (2 : k) (φ₀.injective (by simpa only [map_ofNat,map_zero] using eq))⟩
  have := h t x closed
  have zero := IsZero.of_mono (stalkToFibre (t ≫ (g)) (L V) u 3) (fourierFiniteProperModel_thirdTarget k t u)
  have van := fourierPlane_thirdStalk_of_properStalk k F x (zero.of_iso (Φ.mapIso e))
  let c := (EndpointOrthogonality.finiteParameterHigherPush (p := (π)) (a := p) (q := r) (s := 𝟙 _) (ZMod 2)
    (Category.comp_id _).symm 3).app (L T)
  let i := (Functor.sheafPushforwardContinuousId' (EndpointOrthogonality.thickeningSiteId _) M _).app (((pf r).rightDerived 3).obj (L T))
  exact (van.of_iso (Φ.mapIso (c ≪≫ i)).symm).of_iso
    ((EtaleField.strictDirectImageCohomology (geometricPoint x) r 3).app (L T)).symm

theorem fourierAffinePlane_binaryBound_of_closedFiniteProperInjective (h : FourierPlaneClosedFiniteProperInjective k) :
    FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin 2) k))) 2 2 :=
  fourierAffinePlane_binaryBound_of_closedStrictThird k (fourierPlane_closedStrictThird_of_closedFiniteProperInjective k h)

/-- The plane portion of the ordinary support input on the original finite-field realization. -/
theorem geometricRanks_fourierSupport_of_closedFiniteProperInjective (E : EtaleData)
    (ι : EllipticArtinSchreier.Coeff →+* ℂ)
    (fourier : Claim.perverseFourierInput (E.withGeometricRanks ι))
    (plane : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → FourierPlaneClosedFiniteProperInjective (Alg k))
    (constant : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ e, FourierFiniteModelConstantCritical (Alg k) (e+3))
    (top : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ e, FourierFiniteEtaleAffineBinaryBound (Alg k) (e+2)) :
    Claim.fourierSupport (E.withGeometricRanks ι) :=
  geometricRanks_fourierSupport_of_closedStrictThird E ι fourier
    (fun k _ _ odd ↦ by
      have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
        (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
      intro T p _ _ z hz
      exact fourierPlane_closedStrictThird_of_closedFiniteProperInjective _ (plane k odd) p z hz) constant top

end DimensionGrowth
