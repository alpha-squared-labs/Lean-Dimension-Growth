/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierProjectiveCubeDimension
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSteinClosedPencil

/-! Closed-stalk vanishing for a Stein pencil with finite coordinates,
and the ordinary binary top group of finite surfaces over a product of lines. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "M" => ModuleCat.{0} (ZMod 2)
local notation:max "L" X:arg => (constantSheaf (Scheme.smallEtaleTopology X) M).obj (ModuleCat.of (ZMod 2) (ZMod 2))
variable {K : Type} [Field K] [NeZero (2 : K)]
local notation "b" => (projectiveLine K ↘ Spec (.of K))

/-- In degrees above twice the geometric fibre dimension, the target of the
canonical proper base-change map vanishes in the original coefficient universe.
Injectivity of that one map therefore suffices to kill the stalk. -/
theorem fourierProperHighStalk_of_mono {Y C : Scheme.{0}} (c : C ⟶ Spec (.of K))
    (g : Y ⟶ C) [IsProper g] {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ C)
    {R : Type} [CommRing R] (F : Sheaf Y.smallEtaleTopology (ModuleCat.{0} R))
    (a e n : ℕ) (ann : 2^a • 𝟙 F = 0) (dim : topologicalKrullDim (pullback g s : Scheme.{0}) ≤ e)
    (high : 2*e < n) [Mono (stalkToFibre g F s n)] :
    IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj (((push g R).rightDerived n).obj F)) := by
  let π := pullback.snd g s
  have : IsProper π := MorphismProperty.pullback_snd _ _ (inferInstanceAs (IsProper g))
  have : CompactSpace (pullback g s : Scheme.{0}) := QuasiCompact.compactSpace_of_compactSpace π
  have : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (Spec.preimage (s ≫ c)).hom).mpr (NeZero.ne (2 : K))⟩
  let P := arithmeticPullback (pullback.fst g s) (ModuleCat.{0} R)
  have := fourierModuleCohomology_zero_of_annihilator (P.obj F) (fourierGeometricQcqsVanishing e π dim a)
    (coefficientAnnihilator_map P ann) (by omega : e+e < n)
  exact IsZero.of_mono (stalkToFibre g F s n) (ModuleCat.isZero_iff_subsingleton.mpr
    (EndpointOrthogonality.geometricModuleDerivedSections (P.obj F) n).addCommGroupIsoToAddEquiv.injective.subsingleton)

/-- A pencil has finite coordinates when its source is finite over the
product of the parameter line and the indicated projective coordinate lines. -/
def FourierFinitePencilCoordinates (e : ℕ) {Y : Scheme.{0}} (f : Y ⟶ projectiveLine K) : Prop :=
  ∃ h : Y ⟶ pullback (b) (fourierGluedCube K e).p, IsFinite h ∧ h ≫ pullback.fst _ _ = f

/-- Any separated factorization of a pencil with finite coordinates
has vanishing high stalks at every geometric point of the intermediate base. -/
theorem fourierFinitePencilCoordinates_stalks {Y C : Scheme.{0}} (v : C ⟶ projectiveLine K)
    [IsSeparated v] (g : Y ⟶ C) (e : ℕ) (coord : FourierFinitePencilCoordinates e (g ≫ v))
    (F : Sheaf Y.smallEtaleTopology M) (x : C) (n : ℕ) (high : 2*e < n) :
    IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj (((push g (ZMod 2)).rightDerived n).obj F)) := by
  obtain ⟨h,_,fac⟩ := coord
  have rel := (FourierBinaryRelativeDimension (2*e)).universally_le _
    (fourierFiniteCubePencil_dimension K e (b) v g h fac.symm)
  exact (Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.map_isZero (rel F n high)

/-- On pencils admitting no finite coordinate map it suffices to prove
injectivity of the canonical comparison at closed points in the stated degrees. -/
theorem fourierSteinClosedVanishing_of_noFiniteCoordinates (e : ℕ)
    (remaining : ∀ (Y C : Scheme.{0}) [IsIntegral Y] [IsNormal Y] [IsIntegral C] [IsNormal C]
      (v : C ⟶ projectiveLine K) [IsFinite v] [IsDominant v] (g : Y ⟶ C)
      [IsProper g] [IsDominant g] [GeometricallyConnected g],
      topologicalKrullDim C = 1 → topologicalKrullDim Y = (e+1 : ℕ) →
      (∀ {Ω : Type} [Field Ω] (s : Spec (.of Ω) ⟶ C), topologicalKrullDim (pullback g s : Scheme.{0}) ≤ e) →
      ¬ FourierFinitePencilCoordinates e (g ≫ v) →
      ∀ x : C, IsClosed ({x} : Set C) → ∀ n, 2*e < n →
        Mono (stalkToFibre g (L Y) (geometricPoint x) n)) :
    FourierSteinClosedVanishing K e := by
  intro Y C _ _ _ _ v _ _ g _ _ _ dimC dimY fibres
  by_cases coord : FourierFinitePencilCoordinates e (g ≫ v)
  · exact fun x _ n hn ↦ fourierFinitePencilCoordinates_stalks v g e coord (L Y) x n hn
  · intro x hx n high
    have := remaining Y C v g dimC dimY fibres coord x hx n high
    exact fourierProperHighStalk_of_mono (v ≫ (b)) g (geometricPoint x) (L Y) 1 e n
      (by simpa only [pow_one] using coefficientAnnihilator_of_ring (L Y) (ZMod.natCast_self 2))
      (fibres _) high

/-- Every integral proper surface with a dominant pencil finite over a product
of two lines has a binary fundamental class, including singular surfaces. -/
theorem fourierFiniteCubeSurface_top [IsAlgClosed K] {X : Scheme.{0}} [IsIntegral X]
    (f : X ⟶ projectiveLine K) [IsProper f] [IsDominant f]
    (coord : FourierFinitePencilCoordinates 1 f) (dim : topologicalKrullDim X = 2) :
    Nonempty (fourierOrdinaryConstantBinary X 4 ≃+ ZMod 2) := by
  have : IsProper (b) := projectiveLine_isProper_inst K
  obtain ⟨Y,C,_,_,_,_,ν,_,_,v,_,_,g,_,_,_,fac,dimC,dimY,fibres,_,⟨cmp⟩⟩ :=
    fourierSteinPencilModel f 1 (by simpa using dim)
  let c := v ≫ (b)
  let E := SeparableClosure (C.residueField (genericPoint C))
  let T := AlgebraicClosure E
  let t := Spec.algebraMap E T ≫ geometricPoint (genericPoint C)
  let emb := (Spec.preimage (t ≫ c)).hom
  have : NeZero (2 : T) := ⟨by simpa only [map_ofNat] using (map_ne_zero emb).mpr (NeZero.ne (2 : K))⟩
  have : IrreducibleSpace (pullback g t : Scheme.{0}) := fourierSteinPencil_genericFibre g
  have : IsProper (pullback.snd g t) := MorphismProperty.pullback_snd _ _ (inferInstanceAs (IsProper g))
  have top := fourierIrreducibleProperCurveTop (pullback.snd g t) (fourierPencil_genericDimension c g 1 dimY dimC)
  obtain ⟨h,_,eq⟩ := coord
  have coords : FourierFinitePencilCoordinates 1 (g ≫ v) := ⟨ν ≫ h,by infer_instance, by rw [Category.assoc,eq,fac]⟩
  obtain ⟨total⟩ := fourierPencilTop_of_closedStalks c g 1 dimC (fibres t)
    (fun x _ n hn ↦ fourierFinitePencilCoordinates_stalks v g 1 coords (L Y) x n hn) top
  exact ⟨cmp.trans total⟩

end DimensionGrowth
