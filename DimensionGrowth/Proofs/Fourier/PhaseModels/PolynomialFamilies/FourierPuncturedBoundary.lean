/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPuncturedLocalRing
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneBoundaryInertiaStalk

/-! At a geometric point on the zero section of a parameter, the punctured
strict-local chart is the strict-local pullback of the rational generic fibre. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {k Ω : Type} [Field k] [Field Ω] [IsSepClosed Ω]
local notation "B" => Polynomial k
local notation "L" => RatFunc k
local notation "D" => Localization.Away (Polynomial.X : B)
local notation "η" => Spec.algebraMap B L
local notation "j₀" => Spec.algebraMap B D
variable {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of (Polynomial k))) (t : Spec (CommRingCat.of Ω) ⟶ X)
local notation "σ" => (chartOverCone t).pt.hom
local notation "G" => etaleCartierRingGerm t
local notation "θ" => (Spec.preimage ((σ) ≫ π)).hom
local notation "j" => pullback.snd (j₀) π
local notation "g" => pullback.snd (η) π
local notation "p" => pullback.fst (η) π

/-- The generic fibre factors through the punctured coordinate chart. -/
def fourierPuncture_genericFactor : pullback (η) π ⟶ pullback (j₀) π := by
  have unit : IsUnit (algebraMap B L Polynomial.X) :=
    isUnit_iff_ne_zero.mpr (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_ne_zero.mpr Polynomial.X_ne_zero))
  let lift : D →+* L := IsLocalization.Away.lift Polynomial.X unit
  have e : Spec.map (CommRingCat.ofHom lift) ≫ (j₀) = (η) := by
    change Spec.map (CommRingCat.ofHom lift) ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact IsLocalization.Away.lift_eq _ unit x
  exact pullback.lift ((p) ≫ Spec.map (CommRingCat.ofHom lift)) (g)
    (by rw [Category.assoc,e,pullback.condition])

@[reassoc (attr := simp)] theorem fourierPuncture_genericFactor_comp : fourierPuncture_genericFactor π ≫ (j) = (g) :=
  pullback.lift_snd ..

attribute [local instance] geometricGerm_henselian

theorem fourierPuncture_center (zero : Polynomial.X ∈ ((t ≫ π) default).asIdeal) :
    (θ) Polynomial.X ∈ IsLocalRing.maximalIdeal G := by
  let l := (Deligne.strictLocalizationPoint t).left
  have fac : l ≫ (σ) = t := Over.w (Deligne.strictLocalizationPoint t)
  let z : PrimeSpectrum G := l (default : Spec (.of Ω))
  apply IsLocalRing.le_maximalIdeal z.isPrime.ne_top
  change Polynomial.X ∈ ((Spec.map (CommRingCat.ofHom (θ))) (l (default : Spec (.of Ω)))).asIdeal
  have e : l ≫ Spec.map (CommRingCat.ofHom (θ)) = t ≫ π := by
    rw [show Spec.map (CommRingCat.ofHom (θ)) = (σ) ≫ π from Spec.map_preimage _, ← Category.assoc, fac]
  exact (congrArg (fun u : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of (Polynomial k)) ↦ Polynomial.X ∈ (u default).asIdeal) e).mpr zero

/-- The comparison between the two actual strict-local fibres respects the
map to the punctured chart, so it also respects coefficients there. -/
theorem fourierPuncture_strictComparison (zero : Polynomial.X ∈ ((t ≫ π) default).asIdeal) :
    ∃ e : pullback (σ) (j) ≅ pullback (σ) (g),
      e.hom ≫ pullback.snd (σ) (g) ≫ fourierPuncture_genericFactor π = pullback.snd (σ) (j) := by
  have center := fourierPuncture_center π t zero
  have outerG := fourierPuncture_genericSquare (A := G) (θ) center
  have outerJ := fourierPuncture_openSquare (A := G) (θ)
  have base : Spec.map (CommRingCat.ofHom (θ)) = (σ) ≫ π := Spec.map_preimage _
  rw [base] at outerG outerJ
  let sg := (outerG.flip.of_right' (IsPullback.of_hasPullback (η) π)).flip
  let sj := (outerJ.flip.of_right' (IsPullback.of_hasPullback (j₀) π)).flip
  let e := sj.isoPullback.symm ≪≫ sg.isoPullback
  refine ⟨e, ?_⟩
  apply (cancel_mono (j)).mp
  apply (cancel_epi sj.isoPullback.hom).mp
  simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, fourierPuncture_genericFactor_comp,
    Iso.hom_inv_id_assoc]
  rw [← pullback.condition, ← pullback.condition, sg.isoPullback_hom_fst_assoc, sj.isoPullback_hom_fst_assoc]

variable [IsAlgClosed k] [NeZero (2 : k)] {R : Type} [CommRing R] [IsAffine X]
local notation "M" => ModuleCat.{0} R
local notation "sec" S:arg => (sheafSections (Scheme.smallEtaleTopology S) M).obj (op (baseObject S))

omit [IsAlgClosed k] [NeZero (2 : k)] in
/-- At a point of the zero fibre, a cohomological bound for affine schemes
of the dimension of the generic fibre bounds the direct image from the puncture. -/
theorem fourierPuncture_boundaryStalk_of_affineBound [LocallyOfFiniteType π] (d b : ℕ)
    (dim : topologicalKrullDim (pullback (η) π : Scheme.{0}) ≤ d)
    (zero : Polynomial.X ∈ ((t ≫ π) default).asIdeal)
    (F : Sheaf (pullback (j₀) π).smallEtaleTopology M) (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : b < q)
    (bound : ∀ {Y : Scheme.{0}} [IsAffine Y] (f : Y ⟶ Spec (.of (RatFunc k))) [LocallyOfFiniteType f],
      topologicalKrullDim Y ≤ d → FourierAnnihilatorBound Y (2^a) b) :
    IsZero ((Scheme.pointSmallEtale t).sheafFiber.obj (((push (j) R).rightDerived q).obj F)) := by
  have : IsAffineHom (g) := MorphismProperty.pullback_snd _ _ (inferInstanceAs (IsAffineHom (η)))
  have : IsAffineHom (j) := MorphismProperty.pullback_snd _ _ (inferInstanceAs (IsAffineHom (j₀)))
  have : IsAffine (pullback (η) π) := isAffine_of_isAffineHom (g)
  have : IsAffine (pullback (j₀) π) := isAffine_of_isAffineHom (j)
  have : LocallyOfFiniteType (p) := MorphismProperty.pullback_fst _ _ inferInstance
  obtain ⟨e,he⟩ := fourierPuncture_strictComparison π t zero
  let D₁ := chartEtaleDiagram t ⋙ etaleBaseChange (g)
  let c₁ := (Over.pullback (g)).mapCone (chartOverCone t)
  let z := e.hom ≫ pullback.snd (σ) (g)
  let tip : Over.mk z ≅ c₁.pt := Over.isoMk e rfl
  let c := c₁.extend tip.hom
  have aff (i : smallPointedChart t) : IsAffine (D₁.obj i).left :=
    inferInstanceAs (IsAffine ((strictFibreDiagram t (g)).obj i))
  let h := fourierPuncture_genericFactor π
  let P := arithmeticPullback h M
  have van := fourierField_etaleLimit_of_affineBound (E := L) (p) D₁ c d b dim
    (IsLimit.extendIso tip.hom (isLimitOfPreserves _ (EtaleBaseChange.chartOverIsLimit t)))
    (P.obj F) a q (coefficientAnnihilator_map P ann) high bound
  have hz : z ≫ h = pullback.snd (σ) (j) := by simpa [z,h,Category.assoc] using he
  let i := ((arithmeticPullbackComp M z h).app F).symm ≪≫
    eqToIso (congrArg (fun u ↦ (arithmeticPullback u M).obj F) hz)
  let H := (sec (pullback (σ) (j))).rightDerived q
  exact (van.of_iso (H.mapIso i).symm).of_iso ((EtaleField.strictDirectImageCohomology t (j) q).app F)

/-- For an affine chart over the parameter line with a finite-type generic
fibre of dimension at most one, the higher direct image from the puncture
has zero geometric stalk in degrees at least three along the zero fibre. -/
theorem fourierPuncture_boundaryStalk [LocallyOfFiniteType π]
    (dim : topologicalKrullDim (pullback (η) π : Scheme.{0}) ≤ 1)
    (zero : Polynomial.X ∈ ((t ≫ π) default).asIdeal)
    (F : Sheaf (pullback (j₀) π).smallEtaleTopology M) (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : 2 < q) :
    IsZero ((Scheme.pointSmallEtale t).sheafFiber.obj (((push (j) R).rightDerived q).obj F)) := by
  exact fourierPuncture_boundaryStalk_of_affineBound π t 1 2 dim zero F a q ann high
    (fun f _ h ↦ fourierFunctionField_affineCurveBound k (RatFunc k) f h a)

section Plane
local notation "π₁" => Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B))

/-- On the reciprocal-coordinate affine chart of the plane the punctured
direct image vanishes in degrees at least three at every geometric point of the boundary. -/
theorem fourierPlane_puncturedBoundaryStalk (t : Spec (.of Ω) ⟶ Spec (.of (Polynomial B)))
    (zero : Polynomial.X ∈ ((t ≫ (π₁)) default).asIdeal)
    (F : Sheaf (pullback (j₀) (π₁)).smallEtaleTopology M) (a q : ℕ)
    (ann : 2^a • 𝟙 F = 0) (high : 2 < q) : IsZero ((Scheme.pointSmallEtale t).sheafFiber.obj
      (((push (pullback.snd (j₀) (π₁)) R).rightDerived q).obj F)) := by
  have : LocallyOfFiniteType (π₁) := inferInstanceAs (LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap B (Polynomial B)))))
  apply fourierPuncture_boundaryStalk (π₁) t _ zero F a q ann high
  let iso := pullbackSymmetry (η) (π₁) ≪≫ fourierPolynomialProjection_fibreIso (η)
  rw [(Scheme.homeoOfIso iso).isHomeomorph.topologicalKrullDim_eq]
  change topologicalKrullDim (PrimeSpectrum (Polynomial L)) ≤ 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, Polynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field]
  simp
end Plane

end DimensionGrowth
