/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierOrdinarySurfaceLeray

/-! The ordinary affine plane induction, tested on the actual coordinate
projection of each finite model. The degree-two comparison is needed only
over the generic point of the base curve. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
namespace DimensionGrowth
open EtaleCompactSections
open scoped EtaleCompactSections.BoundaryCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "M" => ModuleCat.{0} (ZMod 2)
local notation:max "L" T:arg => (constantSheaf (Scheme.smallEtaleTopology T) M).obj (ModuleCat.of (ZMod 2) (ZMod 2))

section FiniteModel
variable {A : Type} [CommRing A] {T : Scheme.{0}} (p : T ⟶ Spec (.of A[X])) [IsFinite p]
local notation "r" => p ≫ Spec.map (CommRingCat.ofHom (C : A →+* A[X]))
variable (F : Sheaf T.smallEtaleTopology M) {E : Type} [Field E] [IsSepClosed E] (s : Spec (.of E) ⟶ Spec (.of A))

/-- Every actual geometric base-change target of a finite model vanishes
above one, also at the potentially imperfect generic residue field. -/
theorem fourierFiniteModel_baseChangeTarget [NeZero (2 : E)] (q : ℕ) (high : 1 < q) :
    IsZero (((EtaleBaseChange.push (pullback.snd (r) s) (ZMod 2)).rightDerived q).obj
      ((arithmeticPullback (pullback.fst (r) s) M).obj F)) := by
  apply EndpointOrthogonality.geometricModuleHigher_isZero
  exact fourierModuleCohomology_zero_of_annihilator _ (m := 2) (d := 1)
    (by simpa only [pow_one] using fourierFiniteModel_geometricFibreBinaryBound s p 1)
    (coefficientAnnihilator_of_ring _ (ZMod.natCast_self 2)) high

/-- A monic comparison to this geometric target kills the corresponding
stalk of the relative image. -/
theorem fourierFiniteModel_stalk_of_mono {K : Type} [Field K] [NeZero (2 : K)]
    (b : Spec (.of A) ⟶ Spec (.of K)) (q : ℕ) (high : 1 < q)
    (mono : Mono (EtaleBaseChange.higher (r) s (pullback.fst (r) s) (pullback.snd (r) s)
      pullback.condition F q)) :
    IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj (((EtaleBaseChange.push (r) (ZMod 2)).rightDerived q).obj F)) := by
  let φ : K →+* E := (Spec.preimage (s ≫ b)).hom
  have : NeZero (2 : E) := ⟨fun h ↦ NeZero.ne (2 : K) (φ.injective (by simpa only [map_ofNat, map_zero] using h))⟩
  let a := EtaleBaseChange.higher (r) s (pullback.fst (r) s) (pullback.snd (r) s) pullback.condition F q
  have : Mono a := mono
  have target := fourierFiniteModel_baseChangeTarget p F s q high
  have pulled := IsZero.of_mono_eq_zero a (target.eq_of_tgt _ _)
  let P := ((EtaleBaseChange.push (r) (ZMod 2)).rightDerived q).obj F
  have ez := (Scheme.pointSmallEtale (𝟙 (Spec (.of E)))).sheafFiber.map_isZero pulled
  have iso := (arithmeticPullbackStalk s M (𝟙 (Spec (.of E)))).app P
  simpa only [Category.id_comp] using ez.of_iso iso.symm
end FiniteModel

variable (K : Type) [Field K]
local notation "B" => Spec (.of K[X])
local notation "π" => Spec.map (CommRingCat.ofHom (C : K[X] →+* (K[X])[X]))

/-- The two ordinary comparisons tested on the finite models for the plane:
degree two at the generic point and degree three at every point of the line. -/
def FourierPlaneProjectionComparison : Prop :=
  ∀ {T : Scheme.{0}} (p : T ⟶ Spec (.of (K[X])[X])) [IsFinite p] [Surjective p],
    let r := p ≫ (π)
    let test (x : B) (q : ℕ) := Mono (EtaleBaseChange.higher r (geometricPoint x)
      (pullback.fst r (geometricPoint x)) (pullback.snd r (geometricPoint x)) pullback.condition (L T) q)
    test (genericPoint (B)) 2 ∧ ∀ x, test x 3

variable [IsAlgClosed K] [NeZero (2 : K)]

/-- In the ordinary two-dimensional affine induction, the two specified
stalk comparisons suffice for every binary coefficient sheaf on the plane. -/
theorem fourierAffinePlane_binaryBound_of_projectionComparison (comparison : FourierPlaneProjectionComparison K) :
    FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin 2) K))) 2 2 := by
  apply (fourierAffineBinaryBound_iff_finiteModelConstant K 1 fourierAffineLine_binaryBound).2
  intro T f _ _
  let e := (MvPolynomial.finSuccEquiv K 1).trans (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)))
  let i := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.symm.op
  let p := f ≫ i.hom
  have : IsFinite p := inferInstanceAs (IsFinite (f ≫ i.hom))
  have : Surjective p := inferInstanceAs (Surjective (f ≫ i.hom))
  obtain ⟨gen,all⟩ := comparison p
  let b := Spec.algebraMap K K[X]
  have dim : topologicalKrullDim (B) ≤ 1 := by
    change topologicalKrullDim (PrimeSpectrum K[X]) ≤ 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, Polynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field]
    simp
  have z := fourierFiniteModel_stalk_of_mono p (L T) (geometricPoint (genericPoint (B))) b 2 (by decide) gen
  have genAb := ((forget₂ M AddCommGrpCat.{0}).map_isZero z).of_iso
    (((Scheme.pointSmallEtale (geometricPoint (genericPoint (B)))).sheafFiberCompIso (forget₂ M AddCommGrpCat.{0})).app _)
  have third : IsZero (((EtaleBaseChange.push (p ≫ (π)) (ZMod 2)).rightDerived 3).obj (L T)) := by
    apply EtaleLinearHom.geometricStalks_conservative.isZero_iff.mpr
    intro x
    exact fourierFiniteModel_stalk_of_mono p (L T) (geometricPoint x) b 3 (by decide) (all x)
  have van := fourierOrdinarySurface_leray b dim (p ≫ (π)) (L T) genAb third
  exact (fourierFiniteModel_constantCohomology T 3).symm.injective.subsingleton

/-- On the geometric realization of `Claim.fourierSupport` the ordinary input in dimension
two consists of the two pointwise comparisons. The higher-dimensional
finite-model tests start in dimension three. -/
theorem geometricRanks_fourierSupport_of_planeProjection (E : EtaleData)
    (ι : EllipticArtinSchreier.Coeff →+* ℂ)
    (fourier : Claim.perverseFourierInput (E.withGeometricRanks ι))
    (plane : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → FourierPlaneProjectionComparison (Alg k))
    (constant : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ e, FourierFiniteModelConstantCritical (Alg k) (e+3))
    (top : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ e, FourierFiniteEtaleAffineBinaryBound (Alg k) (e+2)) :
    Claim.fourierSupport (E.withGeometricRanks ι) := by
  apply geometricRanks_fourierSupport_of_finiteModelConstant E ι fourier _ top
  intro k _ _ odd e
  cases e with
  | zero =>
    have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
      (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
    intro T f _ _
    exact (fourierAffineBinaryBound_iff_finiteModelConstant (Alg k) 1 fourierAffineLine_binaryBound).1
      (fourierAffinePlane_binaryBound_of_projectionComparison (Alg k) (plane k odd)) f
  | succ n => exact constant k odd n

end DimensionGrowth
