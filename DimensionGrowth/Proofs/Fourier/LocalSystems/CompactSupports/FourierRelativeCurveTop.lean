/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierProperTopBinary
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierTwoAffineProperStalk
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBinarySurfaceFibration

/-! The top Leray group for a relative curve. On a proper irreducible base
the generic binary second image determines this group in every dimension. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {Λ : Type} [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ
local notation:max "Γ" S:arg => (sheafSections (Scheme.smallEtaleTopology S) M).obj (op (baseObject S))

/-- If the base has bound m for sheaves of exponent n and the relative images
of F vanish above two, the whole top group is computed from its second image. -/
def fourierRelativeCurveTop {X S : Scheme.{0}} (f : X ⟶ S)
    (F : Sheaf X.smallEtaleTopology M) (n m : ℕ) (bound : FourierAnnihilatorBound S n m)
    (ann : n • 𝟙 F = 0)
    (relative : ∀ q, 2 < q → IsZero (((EtaleBaseChange.push f Λ).rightDerived q).obj F)) :
    Sheaf.H.{0} (underlyingAbelian F) (m+2) ≃+
      Sheaf.H.{0} (underlyingAbelian (((EtaleBaseChange.push f Λ).rightDerived 2).obj F)) m := by
  let D := EtaleBaseChange.push f Λ
  have := EtaleNearbyCycles.pullback_finiteLimits (R := Λ) f
  have : D.PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((etaleBaseChange f).sheafAdjunctionContinuous M S.smallEtaleTopology X.smallEtaleTopology)
  let e : (etaleBaseChange f).obj (baseObject S) ≅ baseObject X :=
    MorphismProperty.Over.isoMk (asIso (pullback.snd (𝟙 S) f)) (Category.comp_id _)
  let cf : D ⋙ Γ S ≅ Γ X := (sheafSections X.smallEtaleTopology M).mapIso e.op.symm
  have zero (q : ℕ) (hq : q ≤ 1) (i : ℕ) (hi : i ∈ ({m+2,m+3} : Set ℕ)) :
      IsZero (((Γ S).rightDerived (i-q)).obj ((D.rightDerived q).obj F)) := by
    have van := fourierModuleCohomology_zero_of_annihilator ((D.rightDerived q).obj F) bound
      (coefficientAnnihilator_map (D.rightDerived q) ann) (q := i-q) (by rcases hi with rfl | rfl <;> omega)
    exact ModuleCat.isZero_iff_subsingleton.mpr
      (EndpointOrthogonality.geometricModuleDerivedSections _ (i-q)).addCommGroupIsoToAddEquiv.injective.subsingleton
  let edge := ((Functor.rightDerivedIsoOfNatIso cf (m+2)).app F).symm ≪≫
    fourierCompositeTopOfRelativeCurveOfWindow D (Γ S) F m zero relative
  exact (EndpointOrthogonality.geometricModuleDerivedSections F (m+2)).addCommGroupIsoToAddEquiv.symm.trans
    (((forget₂ M AddCommGrpCat.{0}).mapIso edge).addCommGroupIsoToAddEquiv.trans
      (EndpointOrthogonality.geometricModuleDerivedSections _ m).addCommGroupIsoToAddEquiv)

/-- For a finite model of the projective line over a finite type geometric
affine base, the comparison in degree d+2 requires only the dimension bound. -/
def fourierAffineRelativeLineModelTop {K : Type} [Field K] [IsSepClosed K] [NeZero (2 : K)]
    (A : Type) [CommRing A] (p : Spec (.of A) ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    (d : ℕ) (dim : topologicalKrullDim (Spec (.of A) : Scheme.{0}) ≤ d)
    {X : Scheme.{0}} (t : X ⟶ projectiveLine A) [IsFinite t]
    (F : Sheaf X.smallEtaleTopology M) (a : ℕ) (ann : 2^a • 𝟙 F = 0) :
    Sheaf.H.{0} (underlyingAbelian F) (d+2) ≃+ Sheaf.H.{0} (underlyingAbelian
      (((EtaleBaseChange.push (t ≫ (projectiveLine A ↘ Spec (.of A))) Λ).rightDerived 2).obj F)) d := by
  have unit : IsUnit (2 : A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (NeZero.ne (2 : K))).map (Spec.preimage p).hom
  exact fourierRelativeCurveTop _ F (2^a) d (fourierGeometricAffineVanishing d K p dim a) ann
    (fourierRelativeLine_higherDirectImage A t unit F a ann)

local notation "F₂" => ZMod 2
local notation "B" => ModuleCat.{0} F₂
local notation:max "L" S:arg => (constantSheaf (Scheme.smallEtaleTopology S) B).obj (ModuleCat.of F₂ F₂)
variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]

/-- Binary module sheaves agreeing on a nonempty open of an irreducible proper
base have isomorphic ordinary top groups. No condition is needed on the closed complement. -/
theorem fourierProperTopOfGenericIso {U S : Scheme.{0}} [IrreducibleSpace S] [Nonempty U]
    (u : U ⟶ S) [IsOpenImmersion u] (p : S ⟶ Spec (.of K)) [IsProper p]
    (e : ℕ) (dim : topologicalKrullDim S ≤ (e+1 : ℕ)) (F G : Sheaf S.smallEtaleTopology B)
    (iso : (arithmeticPullback u B).obj F ≅ (arithmeticPullback u B).obj G) :
    Nonempty (Sheaf.H.{0} (underlyingAbelian F) (2*(e+1)) ≃+
      Sheaf.H.{0} (underlyingAbelian G) (2*(e+1))) := by
  obtain ⟨Z,i,closed,outside,small⟩ := fourierDenseOpen_complementDimension u e dim
  let q := 2*e+1
  let N : CompactificationOf (Over.mk p) := ⟨StructuredArrow.mk (𝟙 (Over.mk p)),
    inferInstanceAs (IsOpenImmersion (𝟙 S)),inferInstanceAs (IsProper p)⟩
  let exc (H : Sheaf S.smallEtaleTopology B) := fourierCompactModule_exciseOfAffineAnnihilator
    u (𝟙 S) i p outside 2 e small (fourierGeometricAffineSpace_binaryBound K e)
    H 1 (by simpa only [pow_one] using coefficientAnnihilator_of_ring H (ZMod.natCast_self 2)) q (by dsimp [q]; omega)
  let v := exc F ≪≫ (fourierCompactModuleFunctor (u ≫ 𝟙 S) F₂ (q+1)).mapIso iso ≪≫ (exc G).symm
  rw [show 2*(e+1) = q+1 by dsimp [q]; omega]
  exact ⟨(fourierCompactCohomologyOfProper N F _).symm.trans
    (v.toLinearEquiv.toAddEquiv.trans (fourierCompactCohomologyOfProper N G _))⟩

/-- If the generic second image of a relative curve is the constant binary
line, the total top group is the ordinary top group of its proper base. -/
theorem fourierRelativeCurveTopOfGenericLine {U S X : Scheme.{0}} [IrreducibleSpace S] [Nonempty U]
    (u : U ⟶ S) [IsOpenImmersion u] (p : S ⟶ Spec (.of K)) [IsProper p]
    (e : ℕ) (dim : topologicalKrullDim S ≤ (e+1 : ℕ)) (f : X ⟶ S)
    (F : Sheaf X.smallEtaleTopology B)
    (relative : ∀ q, 2 < q → IsZero (((EtaleBaseChange.push f F₂).rightDerived q).obj F))
    (line : (arithmeticPullback u B).obj (((EtaleBaseChange.push f F₂).rightDerived 2).obj F) ≅ L U) :
    Nonempty (Sheaf.H.{0} (underlyingAbelian F) (2*(e+2)) ≃+ fourierOrdinaryConstantBinary S (2*(e+1))) := by
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian S := { __ := LocallyOfFiniteType.isLocallyNoetherian p }
  have bound : FourierAnnihilatorBound S 2 (2*(e+1)) := by
    simpa only [pow_one,two_mul] using fourierGeometricQcqsVanishing (e+1) p dim 1
  let top := fourierRelativeCurveTop f F 2 (2*(e+1)) bound (coefficientAnnihilator_of_ring F (ZMod.natCast_self 2)) relative
  have generic := fourierProperTopOfGenericIso u p e dim _ (L S)
    (line ≪≫ (arithmeticPullbackConstant B u (ModuleCat.of F₂ F₂)).symm)
  rw [show 2*(e+2) = 2*(e+1)+2 by omega]
  exact generic.map top.trans

section ProperFibres
open EtaleBaseChange Stacks.EtaleCohomology
attribute [local instance] geometricGerm_henselian geometricGerm_residue_isSepClosed

/-- A relative affine chart pulls back to an affine open over every affine base change. -/
theorem fourierRelativeAffineOpen_preimage {S X : Scheme.{0}} (f : X ⟶ S)
    {A : Type} [CommRing A] (b : Spec (.of A) ⟶ S) (T : X.Opens) [IsAffineHom (T.ι ≫ f)] :
    IsAffineOpen ((pullback.snd b f) ⁻¹ᵁ T) := by
  let w := pullback.snd b f
  let e := pullbackLeftPullbackSndIso b f T.ι
  have : IsAffineHom (pullback.fst b (T.ι ≫ f)) := MorphismProperty.pullback_fst _ _ ‹IsAffineHom (T.ι ≫ f)›
  have : IsAffine (pullback w T.ι) := isAffine_of_isAffineHom (e.hom ≫ pullback.fst b (T.ι ≫ f))
  have eq : (pullback.fst w T.ι).opensRange = w ⁻¹ᵁ T := by
    apply TopologicalSpace.Opens.ext
    change Set.range (pullback.fst w T.ι) = w ⁻¹' (T : Set X)
    rw [Scheme.Pullback.range_fst, T.range_ι]
  rw [← eq]
  exact isAffineOpen_opensRange _

private theorem relativeTwoOpen_closedBound {S X : Scheme.{0}} (f : X ⟶ S) [IsProper f]
    (r : ℕ) (dim : ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
      topologicalKrullDim (pullback f s : Scheme.{0}) ≤ r)
    (R : Type) [CommRing R] [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    [NeZero (2 : IsLocalRing.ResidueField R)] (b : Spec (.of R) ⟶ S) (a : ℕ) :
    FourierAnnihilatorBound (closedFibre R (pullback.fst b f)) (2^a) (r+r) := by
  let g := pullback.fst b f
  let z : Spec (.of (IsLocalRing.ResidueField R)) ⟶ Spec (.of R) := residueFieldPoint R
  have : IsProper g := MorphismProperty.pullback_fst _ _ ‹IsProper f›
  have : IsProper (pullback.snd f (z ≫ b)) := MorphismProperty.pullback_snd _ _ ‹IsProper f›
  have : CompactSpace (pullback f (z ≫ b) : Scheme.{0}) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd f (z ≫ b))
  have : QuasiSeparatedSpace (pullback f (z ≫ b) : Scheme.{0}) := quasiSeparatedSpace_of_quasiSeparated (pullback.snd f (z ≫ b))
  let e : closedFibre R g ≅ pullback f (z ≫ b) := pullbackSymmetry g z ≪≫
    pullbackRightPullbackFstIso b f z ≪≫ pullbackSymmetry (z ≫ b) f
  exact (fourierGeometricQcqsVanishing (K := IsLocalRing.ResidueField R) r (pullback.snd f (z ≫ b))
    (dim (Ω := IsLocalRing.ResidueField R) (z ≫ b)) a).finite e.hom

/-- A proper family covered by two opens affine over the base has binary-power
relative cohomological dimension at most 2r if all its geometric fibres have
dimension at most r. The base may be nonaffine or singular. -/
theorem fourierProperTwoRelativeAffines_higher {k : Type} [Field k] [NeZero (2 : k)]
    {S X : Scheme.{0}} (p : S ⟶ Spec (.of k)) (f : X ⟶ S) [IsProper f] (U V : X.Opens)
    [IsAffineHom (U.ι ≫ f)] [IsAffineHom (V.ι ≫ f)] (cover : U ⊔ V = ⊤)
    (r : ℕ) (dim : ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
      topologicalKrullDim (pullback f s : Scheme.{0}) ≤ r)
    (F : Sheaf X.smallEtaleTopology M) (a : ℕ) (ann : 2^a • 𝟙 F = 0) (q : ℕ) (high : 2*r < q) :
    IsZero (((push f Λ).rightDerived q).obj F) := by
  apply EtaleLinearHom.geometricStalks_conservative.isZero_iff.mpr
  intro x
  let s := geometricPoint x
  let R := etaleCartierRingGerm s
  let b := (chartOverCone s).pt.hom
  let w := pullback.snd b f
  let z := residueFieldPoint R
  let κ := IsLocalRing.ResidueField R
  have : NeZero (2 : κ) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (Spec.preimage (z ≫ b ≫ p)).hom).mpr (NeZero.ne (2 : k))⟩
  let i := closedFibreInclusion R (pullback.fst b f)
  let P := arithmeticPullback (i ≫ w) M
  have bound := relativeTwoOpen_closedBound f r dim R b a
  have := fourierModuleCohomology_zero_of_annihilator (P.obj F) bound (coefficientAnnihilator_map P ann)
    (q := q) (by omega)
  have cov : w ⁻¹ᵁ U ⊔ w ⁻¹ᵁ V = ⊤ := by
    change w ⁻¹ᵁ (U ⊔ V) = ⊤
    rw [cover]
    rfl
  let compare := fourierTwoAffineProperStalk s f _ _ cov (fourierRelativeAffineOpen_preimage f b U)
    (fourierRelativeAffineOpen_preimage f b V) (2^a) F ann q
  exact ModuleCat.isZero_iff_subsingleton.mpr compare.injective.subsingleton

end ProperFibres

/-- For a proper family of curves with two relative affine charts, a generic
binary second image suffices to descend its top group by one dimension. -/
theorem fourierProperCurveTopOfGenericSecond {U S X : Scheme.{0}} [IrreducibleSpace S] [Nonempty U]
    (u : U ⟶ S) [IsOpenImmersion u] (p : S ⟶ Spec (.of K)) [IsProper p]
    (e : ℕ) (dim : topologicalKrullDim S ≤ (e+1 : ℕ)) (f : X ⟶ S) [IsProper f]
    (A₁ A₂ : X.Opens) [IsAffineHom (A₁.ι ≫ f)] [IsAffineHom (A₂.ι ≫ f)] (cover : A₁ ⊔ A₂ = ⊤)
    (fibres : ∀ {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S),
      topologicalKrullDim (pullback f s : Scheme.{0}) ≤ 1)
    (F : Sheaf X.smallEtaleTopology B)
    (line : (arithmeticPullback u B).obj (((EtaleBaseChange.push f F₂).rightDerived 2).obj F) ≅ L U) :
    Nonempty (Sheaf.H.{0} (underlyingAbelian F) (2*(e+2)) ≃+ fourierOrdinaryConstantBinary S (2*(e+1))) := by
  apply fourierRelativeCurveTopOfGenericLine u p e dim f F _ line
  intro q hq
  exact fourierProperTwoRelativeAffines_higher p f A₁ A₂ cover 1 fibres F 1
    (by simpa only [pow_one] using coefficientAnnihilator_of_ring F (ZMod.natCast_self 2)) q (by omega)

end DimensionGrowth
