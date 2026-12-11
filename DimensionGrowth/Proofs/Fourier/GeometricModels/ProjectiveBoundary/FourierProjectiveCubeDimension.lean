/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierProperPencilModel
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierCompositeCohomology
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierRelativeCurveTop
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityFreeChartCompactification

/-! Universal bounds on binary direct images of finite covers of products
of projective lines, with the dense affine coordinates specified. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
namespace DimensionGrowth
open EtaleBaseChange EtaleCompactSections Stacks.EtaleCohomology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
local notation "M" => ModuleCat.{0} (ZMod 2)

/-- An upper bound on the étale cohomological dimension for binary module sheaves. -/
def FourierBinaryRelativeDimension (n : ℕ) : MorphismProperty Scheme.{0} :=
  fun X _ f ↦ ∀ (F : Sheaf X.smallEtaleTopology M) q, n < q → IsZero (((push f (ZMod 2)).rightDerived q).obj F)

theorem fourierBinaryRelativeDimension_comp {X Y S : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ S) {a b : ℕ}
    (hf : FourierBinaryRelativeDimension a f) (hg : FourierBinaryRelativeDimension b g) :
    FourierBinaryRelativeDimension (a+b) (f ≫ g) := by
  intro F n hn
  let D := push f (ZMod 2)
  let G := push g (ZMod 2)
  have := EtaleNearbyCycles.pullback_finiteLimits (R := ZMod 2) f
  have : D.PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((etaleBaseChange f).sheafAdjunctionContinuous M Y.smallEtaleTopology X.smallEtaleTopology)
  let e := EndpointOrthogonality.thickeningPushComp (ZMod 2) f g (f ≫ g) rfl
  apply IsZero.of_iso _ ((Functor.rightDerivedIsoOfNatIso e n).app F).symm
  apply fourierCompositeCohomology_zero D G
  intro q hq
  by_cases h : a < q
  · exact (G.rightDerived (n-q)).map_isZero (hf F q h)
  · exact hg _ _ (by omega)

theorem fourierUniversalBinaryDimension_comp {X Y S : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ S) {a b : ℕ}
    (hf : (FourierBinaryRelativeDimension a).universally f) (hg : (FourierBinaryRelativeDimension b).universally g) :
    (FourierBinaryRelativeDimension (a+b)).universally (f ≫ g) := by
  intro X' Z' i₁ i₂ f' H
  have eq := pullback.lift_fst _ _ (H.w.trans (Category.assoc _ _ _).symm)
  rw [← eq] at H ⊢
  exact fourierBinaryRelativeDimension_comp _ _
    (hf _ _ _ (H.of_right (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback i₂ g)))
    (hg _ _ _ (IsPullback.of_hasPullback _ _))

theorem fourierFinite_universalBinaryDimension {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f] :
    (FourierBinaryRelativeDimension 0).universally f := by
  intro X' Y' i b g sq F q high
  have : IsFinite g := MorphismProperty.of_isPullback sq.flip (inferInstanceAs (IsFinite f))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  exact finite_higherDirectImage_zero g (ZMod 2) F d

variable (K : Type) [Field K]
local notation "p₁" => (projectiveLine K ↘ Spec (.of K))

/-- The glued projective line has relative binary dimension at most two
after every scheme base change from the ground field. -/
theorem fourierProjectiveLine_universalBinaryDimension [NeZero (2 : K)] :
    (FourierBinaryRelativeDimension 2).universally (p₁) := by
  intro W S j b f sq F q high
  have : IsProper (p₁) := projectiveLine_isProper_inst K
  have : IsProper f := MorphismProperty.of_isPullback sq.flip ‹IsProper (p₁)›
  let U := (projectiveLineXChart K).opensRange
  let V := (projectiveLineYChart K).opensRange
  have aff (O : (projectiveLine K).Opens) [IsAffine O.toScheme] : IsAffineHom ((j ⁻¹ᵁ O).ι ≫ f) :=
    MorphismProperty.of_isPullback ((isPullback_morphismRestrict j O).paste_vert sq.flip)
      (inferInstanceAs (IsAffineHom (O.ι ≫ (p₁))))
  have : IsAffine U.toScheme := isAffineOpen_opensRange _
  have : IsAffine V.toScheme := isAffineOpen_opensRange _
  have := aff U
  have := aff V
  have cover : j ⁻¹ᵁ U ⊔ j ⁻¹ᵁ V = ⊤ := by
    change j ⁻¹ᵁ (U ⊔ V) = ⊤
    rw [show U ⊔ V = ⊤ from fourierRelativeLine_chartCover K]
    rfl
  apply fourierProperTwoRelativeAffines_higher b f _ _ cover 1 _ F 1
    (by simpa only [pow_one] using coefficientAnnihilator_of_ring F (ZMod.natCast_self 2)) q (by omega)
  intro Ω _ _ z
  let geom := (IsPullback.of_hasPullback f z).paste_horiz sq.flip
  exact (Scheme.homeoOfIso geom.isoPullback).isHomeomorph.topologicalKrullDim_eq.trans_le
    (fourierRelativeLine_fieldFibreDimension K (z ≫ b))

/-- Use the affine coordinate chart of the glued projective line as a compactification. -/
def fourierGluedLineCompactification : TauCeti.Compactification (𝔸(Fin 1; Spec (.of K)) ↘ Spec (.of K)) := by
  let u := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  let e := (AffineSpace.SpecIso (Fin 1) (CommRingCat.of K)) ≪≫ Scheme.Spec.mapIso u.toRingEquiv.toCommRingCatIso.symm.op
  have : IsProper (p₁) := projectiveLine_isProper_inst K
  let A := TauCeti.Compactification.ofHom (projectiveLineXChart K) (p₁) (projectiveLineXChart_comp_structureMorphism K)
  refine A.precomp e.hom ?_
  rw [← e.eq_inv_comp]
  change _ = Spec.map (CommRingCat.ofHom u.toRingHom) ≫ (AffineSpace.SpecIso (Fin 1) (.of K)).inv ≫ _
  rw [AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun a ↦ (u.commutes a).symm)

/-- The coordinate affine d-space embedded in the product of d glued projective lines. -/
def fourierGluedCube (d : ℕ) : TauCeti.Compactification (𝔸(Fin d; Spec (.of K)) ↘ Spec (.of K)) := by
  induction d with
  | zero => exact TauCeti.Compactification.identity _
  | succ d ih =>
    refine (ih.prod (fourierGluedLineCompactification K)).precomp (EndpointOrthogonality.splitFreeCoordinates (Spec (.of K)) d).hom ?_
    simp [EndpointOrthogonality.splitFreeCoordinates,EndpointOrthogonality.freeTailProjection]

theorem fourierGluedCube_universalBinaryDimension [NeZero (2 : K)] (d : ℕ) :
    (FourierBinaryRelativeDimension (2*d)).universally (fourierGluedCube K d).p := by
  induction d with
  | zero =>
    change (FourierBinaryRelativeDimension 0).universally (𝔸(Fin 0; Spec (.of K)) ↘ Spec (.of K))
    exact fourierFinite_universalBinaryDimension _
  | succ d ih =>
    let g := (fourierGluedCube K d).p
    change (FourierBinaryRelativeDimension (2*(d+1))).universally (pullback.fst g (p₁) ≫ g)
    rw [show 2*(d+1) = 2+2*d by omega]
    apply fourierUniversalBinaryDimension_comp _ _ _ ih
    exact MorphismProperty.pullback_fst _ _ (fourierProjectiveLine_universalBinaryDimension K)

/-- The bound survives a finite cover and a separated factorization of the pencil base.
The original finite map lands in the product with the original base. -/
theorem fourierFiniteCubePencil_dimension [NeZero (2 : K)] (e : ℕ) {Y C D : Scheme.{0}}
    (b : D ⟶ Spec (.of K)) (v : C ⟶ D) [IsSeparated v] (g : Y ⟶ C)
    (h : Y ⟶ pullback b (fourierGluedCube K e).p) [IsFinite h]
    (fac : g ≫ v = h ≫ pullback.fst _ _) :
    (FourierBinaryRelativeDimension (2*e)).universally g := by
  let q := (fourierGluedCube K e).p
  let a := pullback.fst b q
  let t := pullback.snd v a
  let m := pullback.lift g h fac
  have : IsSeparated t := MorphismProperty.pullback_snd _ _ (inferInstanceAs (IsSeparated v))
  have : IsFinite (m ≫ t) := by
    rw [show m ≫ t = h from pullback.lift_snd _ _ _]
    infer_instance
  have : IsFinite m := IsFinite.of_comp m t
  have bound : (FourierBinaryRelativeDimension (2*e)).universally a :=
    MorphismProperty.pullback_fst _ _ (fourierGluedCube_universalBinaryDimension K e)
  have base : (FourierBinaryRelativeDimension (2*e)).universally (pullback.fst v a) :=
    MorphismProperty.pullback_fst _ _ bound
  rw [← show m ≫ pullback.fst v a = g from pullback.lift_fst _ _ _]
  simpa only [Nat.zero_add] using
    fourierUniversalBinaryDimension_comp m _ (fourierFinite_universalBinaryDimension m) base

end DimensionGrowth
