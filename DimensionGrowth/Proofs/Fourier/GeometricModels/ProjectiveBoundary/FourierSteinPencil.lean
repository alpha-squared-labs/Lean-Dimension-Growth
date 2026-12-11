/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierNormalGenericFibre
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierProperPencilModel
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierPencilTopDirectImage
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.Noetherian
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeNormal
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperCohomologicalDimension.Dimension
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.ToProjectiveLine
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineDimension

/-! Normalization and Stein factorization of the pencil computing the binary top group. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]

/-- Normalizing the source and taking the Stein factor gives a proper map with
geometrically connected fibres to a normal integral curve finite over the line.
The fibres are geometrically irreducible over a nonempty open. The finite
birational change on the source preserves ordinary top cohomology. -/
theorem fourierSteinPencilModel {X : Scheme.{0}} [IsIntegral X] (f : X ⟶ projectiveLine K)
    [IsProper f] [IsDominant f] (e : ℕ) (dim : topologicalKrullDim X = (e+1 : ℕ)) :
    ∃ (Y C : Scheme.{0}) (_ : IsIntegral Y) (_ : IsNormal Y) (_ : IsIntegral C) (_ : IsNormal C)
      (ν : Y ⟶ X) (_ : IsFinite ν) (_ : IsBirational ν) (v : C ⟶ projectiveLine K) (_ : IsFinite v)
      (_ : IsDominant v) (g : Y ⟶ C) (_ : IsProper g) (_ : IsDominant g) (_ : GeometricallyConnected g),
      g ≫ v = ν ≫ f ∧ topologicalKrullDim C = 1 ∧ topologicalKrullDim Y = (e+1 : ℕ) ∧
      (∀ {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ C), topologicalKrullDim (pullback g s : Scheme.{0}) ≤ e) ∧
      (∃ U : C.Opens, Nonempty U ∧ GeometricallyIrreducible (g ∣_ U)) ∧
      Nonempty (fourierOrdinaryConstantBinary X (2*(e+1)) ≃+ fourierOrdinaryConstantBinary Y (2*(e+1))) := by
  let q := projectiveLine K ↘ Spec (.of K)
  have : IsProper q := projectiveLine_isProper_inst K
  have : IsLocallyNoetherian (projectiveLine K) := LocallyOfFiniteType.isLocallyNoetherian q
  let p := f ≫ q
  let Y := normalizationSchemeOverField K p
  let ν := normalizationOverField K p
  let hX := finite_irreducibleComponents_of_locallyOfFiniteType K p
  have : IsIntegral Y := Scheme.isIntegral_normalizationScheme X hX
  have : IsNormal Y := Scheme.isNormal_normalizationScheme X hX
  have : IsFinite ν := isFinite_normalizationOverField K p
  have bir : IsBirational ν := Scheme.isBirational_normalization X hX
  have : IsDominant ν := isDominant_normalizationOverField K p
  have : Surjective ν := ⟨Set.range_eq_univ.mp (ν.isClosedMap.isClosed_range.closure_eq.symm.trans ν.denseRange.closure_range)⟩
  have dimY := (topologicalKrullDim_eq_of_isIntegralHom_of_surjective ν).trans dim
  let r := ν ≫ f
  let C := r.normalization
  let g := r.toNormalization
  let v := r.fromNormalization
  have : IsIntegral C := inferInstanceAs (IsIntegral r.normalization)
  have : IsNormal C := AlgebraicGeometry.isNormal_normalization r (finite_irreducibleComponents_of_locallyOfFiniteType K (ν ≫ p))
  have : IsFinite v := Stacks.SteinFactorization.isFinite_fromNormalization r
  have : IsProper g := Stacks.SteinFactorization.isProper_toNormalization_of_isLocallyNoetherian r
  have : GeometricallyConnected g := Stacks.SteinFactorization.geometricallyConnected_toNormalization r
  have fac : g ≫ v = r := Scheme.Hom.toNormalization_fromNormalization r
  have : IsDominant (g ≫ v) := by rw [fac]; infer_instance
  have : IsDominant v := IsDominant.of_comp g v
  have : Surjective v := ⟨Set.range_eq_univ.mp (v.isClosedMap.isClosed_range.closure_eq.symm.trans v.denseRange.closure_range)⟩
  have dimC := (topologicalKrullDim_eq_of_isIntegralHom_of_surjective v).trans (topologicalKrullDim_projectiveLine K)
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (ν ≫ p)
  have : IsNoetherian Y := { __ := LocallyOfFiniteType.isLocallyNoetherian (ν ≫ p) }
  have : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace (v ≫ q)
  have nontriv : ¬ Subsingleton C := Stacks.Chow.not_subsingleton_of_one_le_topologicalKrullDim dimC.ge
  refine ⟨Y,C,‹_›,‹_›,‹_›,‹_›,ν,‹_›,bir,v,‹_›,‹_›,g,‹_›,inferInstance,‹_›,fac,dimC,dimY,?_,
    fourierNormalFamily_irreducibleOpen g, fourierFiniteBirational_top p ν bir e dim.le⟩
  intro Ω _ t
  exact fourierGeometricFibreDimension g e (fun z ↦ le_natCast_of_add_one_le
    ((topologicalKrullDim_fiber_add_one_le_of_isDominant g nontriv z).trans dimY.le)) t

/-- The top bound on normal proper models with geometrically connected fibres
over a normal integral proper curve finite over the projective line. -/
def FourierSteinPencilBinaryTop (K : Type) [Field K] (e : ℕ) : Prop :=
  ∀ (Y C : Scheme.{0}) [IsIntegral Y] [IsNormal Y] [IsIntegral C] [IsNormal C]
    (v : C ⟶ projectiveLine K) [IsFinite v] [IsDominant v] (g : Y ⟶ C)
    [IsProper g] [IsDominant g] [GeometricallyConnected g],
    topologicalKrullDim C = 1 → topologicalKrullDim Y = (e+1 : ℕ) →
    (∀ {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ C), topologicalKrullDim (pullback g s : Scheme.{0}) ≤ e) →
    (∃ U : C.Opens, Nonempty U ∧ GeometricallyIrreducible (g ∣_ U)) →
    Finite (fourierOrdinaryConstantBinary Y (2*(e+1))) ∧ Nat.card (fourierOrdinaryConstantBinary Y (2*(e+1))) ≤ 2

/-- The Stein pencil test is equivalent to the original ordinary bound. -/
theorem fourierProperOrdinary_iff_steinPencil (e : ℕ) :
    FourierProperOrdinaryBinaryTop K (e+1) ↔ FourierSteinPencilBinaryTop K e := by
  constructor
  · intro top Y C _ _ _ _ v _ _ g _ _ _ _ dim _ _
    let q := projectiveLine K ↘ Spec (.of K)
    have : IsProper q := projectiveLine_isProper_inst K
    exact top Y (g ≫ v ≫ q) dim
  · intro stein
    apply (fourierProperOrdinary_iff_pencil e).mpr
    intro X _ f _ _ dim _
    obtain ⟨Y,C,_,_,_,_,ν,_,_,v,_,_,g,_,_,_,_,dimC,dimY,fibres,good,⟨cmp⟩⟩ := fourierSteinPencilModel f e dim
    obtain ⟨fin,small⟩ := stein Y C v g dimC dimY fibres good
    exact ⟨Finite.of_injective cmp cmp.injective, (Nat.card_congr cmp.toEquiv).trans_le small⟩

/-- The remaining geometric input for `Claim.fourierSupport` can be tested on Stein pencils. -/
theorem geometricRanks_fourierSupport_of_steinPencilTop (E : EtaleData) (ι : EllipticArtinSchreier.Coeff →+* ℂ)
    (fourier : Claim.perverseFourierInput (E.withGeometricRanks ι))
    (top : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ e, FourierSteinPencilBinaryTop (Alg k) (e+1)) :
    Claim.fourierSupport (E.withGeometricRanks ι) := by
  apply geometricRanks_fourierSupport_of_properPencilTop E ι fourier
  intro k _ _ odd e
  have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  exact (fourierProperOrdinary_iff_pencil (e+1)).mp ((fourierProperOrdinary_iff_steinPencil (e+1)).mpr (top k odd e))

end DimensionGrowth
