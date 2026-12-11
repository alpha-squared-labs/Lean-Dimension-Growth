/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricCurveFibre
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveModelCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.DenseOpenDimension

/-! Comparing compact cohomology on two models of a common open.
A proper modification covered by two relatively affine opens preserves
compact cohomology in every degree for bounded torsion coefficients. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {U X Y : Scheme.{0}} (i : U ⟶ X) (j : U ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
  (h : X ⟶ Y) (sq : IsPullback (𝟙 U) i j h) {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
variable (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} R))
local notation "E" => (extensionByZero i R).obj F

include sq in
/-- On a geometric fibre of a modification which is an isomorphism over the open,
the restriction of the extended sheaf has no positive cohomology. -/
theorem fourierSharedOpenGeometricFibre_acyclic {K : Type} [Field K] [IsSepClosed K]
    (t : Spec (.of K) ⟶ Y) (n : ℕ) :
    Subsingleton (Sheaf.H.{0} (underlyingAbelian ((arithmeticPullback (pullback.fst h t) M).obj (E))) (n+1)) := by
  let p := pullback.fst h t
  let b := pullback.snd h t
  by_cases ht : t default ∈ Set.range j
  · have ran : Set.range t ⊆ Set.range j := by
      rintro _ ⟨z,rfl⟩
      rwa [Subsingleton.elim z default]
    let d := IsOpenImmersion.lift j t ran
    have fac : d ≫ j = t := IsOpenImmersion.lift_fac j t ran
    have cart : IsPullback (d ≫ i) (𝟙 _) h t := by
      simpa only [fac] using (IsPullback.of_id_snd (f := d)).paste_horiz sq.flip
    have : IsIso b := by
      have hb : b = cart.isoPullback.inv := by simpa only [Category.comp_id] using cart.isoPullback_inv_snd.symm
      rw [hb]
      infer_instance
    exact finiteGeometricSections_positiveCohomology K b _ n
  · let k := pullback.snd i p
    let G := (arithmeticPullback (pullback.fst i p) M).obj F
    have empty (z : (pullback i p : Scheme.{0})) : False := by
      have a := congrArg (fun f : pullback i p ⟶ X ↦ f z) (pullback.condition (f := i) (g := p))
      have c := congrArg (fun f : pullback h t ⟶ Y ↦ f (k z)) (pullback.condition (f := h) (g := t))
      have w := congrArg (fun f : U ⟶ Y ↦ f (pullback.fst i p z)) sq.w
      apply ht
      refine ⟨pullback.fst i p z,?_⟩
      exact w.trans ((congrArg h a).trans (c.trans (congrArg t (Subsingleton.elim _ default))))
    have zero : IsZero ((extensionByZero k R).obj G) := by
      apply EtaleLinearHom.geometricStalks_conservative.isZero_iff.mpr
      intro x
      exact extensionByZero_boundary k G x (fun ⟨z,_⟩ ↦ empty z)
    let e := (extensionByZeroArithmeticIso (IsPullback.of_hasPullback i p) R).app F
    let A := sheafCompose (pullback h t).smallEtaleTopology (forget₂ M AddCommGrpCat.{0})
    exact AddCommGrpCat.subsingleton_of_isZero ((Abelian.extFunctorObj.{0} _ (n+1)).map_isZero
      (A.map_isZero (zero.of_iso e)))

variable [IsProper h] (V W : X.Opens) [IsAffineHom (V.ι ≫ h)] [IsAffineHom (W.ι ≫ h)]
  (cover : V ⊔ W = ⊤) (m : ℕ) [NeZero m] (ann : m • 𝟙 F = 0)

include sq cover ann in
/-- Proper modifications with a cover by two relatively affine charts
are acyclic on extensions by zero from the locus where they are isomorphisms. -/
theorem fourierSharedOpenProperHigher (n : ℕ) : IsZero (((push h R).rightDerived (n+1)).obj (E)) := by
  have : (extensionByZero i R).IsLeftAdjoint := (extensionByZeroAdjunction i).isLeftAdjoint
  have : PreservesBinaryBiproducts (extensionByZero i R) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have : (extensionByZero i R).Additive := Functor.additive_of_preservesBinaryBiproducts _
  apply EtaleLinearHom.geometricStalks_conservative.isZero_iff.mpr
  intro y
  let s := geometricPoint y
  let cmp := fourierTwoRelativeAffineGeometricStalk s h V W cover m (E)
    (coefficientAnnihilator_map (extensionByZero i R) ann) (n+1)
  let van := fourierSharedOpenGeometricFibre_acyclic i j h sq F (fourierGermAlgebraicPoint s) n
  exact ModuleCat.isZero_iff_subsingleton.mpr (cmp.toEquiv.subsingleton_congr.mpr van)

local notation:max "Γ" S:arg => (sheafSections (Scheme.smallEtaleTopology S) M).obj (op (baseObject S))

include sq cover ann in
/-- Compact cohomology on both models agrees for sheaves killed by one fixed positive integer. -/
def fourierSharedOpenProperCohomology (n : ℕ) : compactCohomology j F n ≃+ compactCohomology i F n := by
  let D := push h R
  have := EtaleNearbyCycles.pullback_finiteLimits (R := R) h
  have : D.PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((etaleBaseChange h).sheafAdjunctionContinuous M Y.smallEtaleTopology X.smallEtaleTopology)
  let z : (etaleBaseChange h).obj (baseObject Y) ≅ baseObject X :=
    MorphismProperty.Over.isoMk (asIso (pullback.snd (𝟙 Y) h)) (Category.comp_id _)
  let cf : D ⋙ Γ Y ≅ Γ X := (sheafSections X.smallEtaleTopology M).mapIso z.op.symm
  have acyclic (q : ℕ) (pos : 0 < q) : IsZero ((D.rightDerived q).obj (E)) := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    exact fourierSharedOpenProperHigher i j h sq F V W cover m ann l
  let edge := ((Functor.rightDerivedIsoOfNatIso cf n).app (E)).symm ≪≫
    Stacks.RightDerivedComp.objIsoOfAcyclicImage D (Γ Y) acyclic
      (fun I _ ↦ Stacks.RightDerivedComp.acyclic_of_injective (Γ Y) (D.obj I)) n
  let idIso := Functor.sheafPushforwardContinuousId' (EndpointOrthogonality.thickeningSiteId U) M U.smallEtaleTopology
  let e := (extensionByZero j R).mapIso (idIso.symm.app F) ≪≫ properDirectImageExtensionByZeroIso sq F
  let H := sheafCompose Y.smallEtaleTopology (forget₂ M AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} Y.smallEtaleTopology n
  exact (H.mapIso e).addCommGroupIsoToAddEquiv.trans
    ((EndpointOrthogonality.geometricModuleDerivedSections _ n).addCommGroupIsoToAddEquiv.symm.trans
      (((forget₂ M AddCommGrpCat.{0}).mapIso edge.symm).addCommGroupIsoToAddEquiv.trans
        (EndpointOrthogonality.geometricModuleDerivedSections (E) n).addCommGroupIsoToAddEquiv))

include sq cover in
/-- A shared nonempty open and a two-chart proper modification suffice
to compare the ordinary binary top groups of irreducible proper models. -/
theorem fourierTwoChartSharedOpenTop {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    [IrreducibleSpace X] [IrreducibleSpace Y] [Nonempty U]
    (p : Y ⟶ Spec (.of K)) [IsProper p] (e : ℕ) (dim : topologicalKrullDim Y ≤ (e+1 : ℕ)) :
    Nonempty (fourierOrdinaryConstantBinary Y (2*(e+1)) ≃+ fourierOrdinaryConstantBinary X (2*(e+1))) := by
  have denseV : DenseRange i := i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  have dimB := (topologicalKrullDim_le_of_isOpenImmersion_of_denseRange K (h ≫ p) i denseV).trans
    (j.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans dim)
  let Λ := ZMod 2
  let L := (constantSheaf (Scheme.smallEtaleTopology U) (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ)
  let n := 2*(e+1)
  let cmp (Z : Scheme.{0}) (o : U ⟶ Z) [IsOpenImmersion o] :=
    (fourierStacksConstantCompactEquiv o Λ n).trans (fourierStacksConstantCompactExtEquiv o Λ n)
  obtain ⟨a⟩ := fourierCompactTop_eq_properOrdinary j p e dim
  obtain ⟨b⟩ := fourierCompactTop_eq_properOrdinary i (h ≫ p) e dimB
  let c := fourierSharedOpenProperCohomology i j h sq L V W cover 2
    (coefficientAnnihilator_of_ring L (ZMod.natCast_self 2)) n
  exact ⟨a.symm.trans ((cmp Y j).symm.trans (c.trans ((cmp X i).trans b)))⟩

/-- A proper birational morphism covered by two relative affine opens
preserves the ordinary top binary group of an integral proper variety. -/
theorem fourierTwoChartBirational_top {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    {A B : Scheme.{0}} [IsIntegral A] [IsIntegral B] (p : A ⟶ Spec (.of K)) [IsProper p]
    (f : B ⟶ A) [IsProper f] (bir : IsBirational f) (V W : B.Opens)
    [IsAffineHom (V.ι ≫ f)] [IsAffineHom (W.ι ≫ f)] (cov : V ⊔ W = ⊤)
    (e : ℕ) (dim : topologicalKrullDim A ≤ (e+1 : ℕ)) :
    Nonempty (fourierOrdinaryConstantBinary A (2*(e+1)) ≃+ fourierOrdinaryConstantBinary B (2*(e+1))) := by
  have : Finite (irreducibleComponents A) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  have : Finite (irreducibleComponents B) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  obtain ⟨O,dense,iso⟩ := exists_dense_open_isIso_morphismRestrict_of_isBirational f bir
    (Or.inl inferInstance) (Or.inl ⟨inferInstance,inferInstance⟩)
  have : Nonempty O := dense.nonempty.to_subtype
  let u := f ∣_ O
  let v := inv u ≫ (f ⁻¹ᵁ O).ι
  have cart : IsPullback (𝟙 O.toScheme) v O.ι f := by
    apply (isPullback_morphismRestrict f O).of_iso (asIso u) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    all_goals simp [u,v]
  exact fourierTwoChartSharedOpenTop v O.ι f cart V W cov p e dim

end DimensionGrowth
