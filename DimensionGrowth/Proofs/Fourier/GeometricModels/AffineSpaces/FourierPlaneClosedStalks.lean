/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericStrictStalk
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictStalkCohomology

/-! Ordinary cohomology on finite models of the affine plane. The generic
higher direct images vanish above degree one. Only degree three on strict
localizations at closed points of the base line remains in the plane test. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Opposite
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange
open scoped EtaleCompactSections.BoundaryCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- Above degree one the actual geometric generic stalk vanishes for every
binary-power-torsion module sheaf on a finite model of the relative line. -/
theorem fourierFiniteModel_genericStalk {A K R Ω : Type} [CommRing A] [IsDomain A] [Field K]
    [NeZero (2 : K)] [CommRing R] [Field Ω] [IsSepClosed Ω] (b : Spec (.of A) ⟶ Spec (.of K))
    {T : Scheme.{0}} (p : T ⟶ Spec (.of A[X])) [IsFinite p] (t : Spec (.of Ω) ⟶ Spec (.of A))
    (generic : t default = genericPoint (Spec (.of A))) (a q : ℕ) (high : 1 < q)
    (F : Sheaf T.smallEtaleTopology (ModuleCat.{0} R)) (ann : 2^a • 𝟙 F = 0) :
    let r := p ≫ Spec.map (CommRingCat.ofHom (C : A →+* A[X]))
    IsZero ((Scheme.pointSmallEtale t).sheafFiber.obj (((push r R).rightDerived q).obj F)) :=
  fourierFiniteModel_genericStalk_of_cech b p t generic a q high F ann
    (fun I _ ↦ EtaleField.strictFibre_injective_affineCechAcyclic t _ I)

variable (K : Type) [Field K]
local notation "M" => ModuleCat.{0} (ZMod 2)
local notation "B" => Spec (.of K[X])
local notation "π" => Spec.map (CommRingCat.ofHom (C : K[X] →+* (K[X])[X]))
local notation:max "L" T:arg => (constantSheaf (Scheme.smallEtaleTopology T) M).obj (ModuleCat.of (ZMod 2) (ZMod 2))

/-- The remaining plane input, stated on the strict-local fibre at each closed
point of the line for the constant binary sheaf on the finite model. -/
def FourierPlaneClosedStrictThird : Prop :=
  ∀ {T : Scheme.{0}} (p : T ⟶ Spec (.of (K[X])[X])) [IsFinite p] [Surjective p],
    ∀ (x : B), IsClosed ({x} : Set (B)) →
    let c := (Over.pullback (p ≫ (π))).mapCone (EtaleBaseChange.chartOverCone (geometricPoint x))
    let F := (arithmeticPullback c.pt.hom M).obj (L T)
    IsZero ((((sheafSections c.pt.left.smallEtaleTopology M).obj (op (baseObject c.pt.left))).rightDerived 3).obj F)

/-- Over a separably closed field the stalk at its identity point detects
vanishing of the full pulled-back sheaf. -/
theorem fourierGeometricPullback_zero_of_stalk {X : Scheme.{0}} {Ω R : Type}
    [Field Ω] [IsSepClosed Ω] [CommRing R] (t : Spec (.of Ω) ⟶ X)
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (zero : IsZero ((Scheme.pointSmallEtale t).sheafFiber.obj F)) :
    IsZero ((arithmeticPullback t (ModuleCat.{0} R)).obj F) := by
  have pts := Scheme.isConservative_pointSmallEtale (fun _ : Unit ↦ 𝟙 (Spec (.of Ω))) (by ext x; simp)
  apply ((pts.jointlyReflectIsomorphisms (ModuleCat.{0} R)).isZero_iff).mpr
  rintro ⟨_,⟨i⟩⟩
  have z : IsZero ((Scheme.pointSmallEtale (𝟙 (Spec (.of Ω)) ≫ t)).sheafFiber.obj F) := by simpa only [Category.id_comp] using zero
  exact z.of_iso ((arithmeticPullbackStalk t (ModuleCat.{0} R) (𝟙 (Spec (.of Ω)))).app F)

variable [NeZero (2 : K)]

/-- The closed strict-fibre condition supplies both geometric base-change
comparisons in the ordinary Leray criterion. -/
theorem fourierPlaneProjectionComparison_of_closedStrictThird (closed : FourierPlaneClosedStrictThird K) :
    FourierPlaneProjectionComparison K := by
  intro T p _ _
  have : IsAffine T := isAffine_of_isAffineHom p
  let r := p ≫ (π)
  let D := push r (ZMod 2)
  have test (x : B) (q : ℕ) (z : IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj
      ((D.rightDerived q).obj (L T)))) : Mono (higher r (geometricPoint x) (pullback.fst r (geometricPoint x))
        (pullback.snd r (geometricPoint x)) pullback.condition (L T) q) :=
    (fourierGeometricPullback_zero_of_stalk (geometricPoint x) _ z).mono _
  have gen (q : ℕ) (h : 1 < q) := fourierFiniteModel_genericStalk (Spec.algebraMap K K[X]) p
    (geometricPoint (genericPoint (B))) (geometricPoint_image _) 1 q h (L T)
    (by simpa using coefficientAnnihilator_of_ring (L T) (ZMod.natCast_self 2))
  refine ⟨test _ 2 (gen 2 (by decide)), fun x ↦ test x 3 ?_⟩
  by_cases hx : x = genericPoint (B)
  · subst x
    exact gen 3 (by decide)
  · have dim : topologicalKrullDim (B) ≤ 1 := by
      change topologicalKrullDim (PrimeSpectrum K[X]) ≤ 1
      rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, Polynomial.ringKrullDim_of_isNoetherianRing,
        ringKrullDim_eq_zero_of_field]
      simp
    exact (closed p x (curve_closedPoint_of_ne_generic dim hx)).of_iso
      ((EtaleField.strictDirectImageCohomology (geometricPoint x) r 3).app (L T))

variable [IsAlgClosed K]

/-- Closed strict-local degree three suffices for the affine plane with arbitrary binary coefficients. -/
theorem fourierAffinePlane_binaryBound_of_closedStrictThird (closed : FourierPlaneClosedStrictThird K) :
    FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin 2) K))) 2 2 :=
  fourierAffinePlane_binaryBound_of_projectionComparison K (fourierPlaneProjectionComparison_of_closedStrictThird K closed)

/-- Fourier rank support from the degree-three closed strict-fibre test in dimension two. -/
theorem geometricRanks_fourierSupport_of_closedStrictThird (E : EtaleData)
    (ι : EllipticArtinSchreier.Coeff →+* ℂ)
    (fourier : Claim.perverseFourierInput (E.withGeometricRanks ι))
    (plane : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → FourierPlaneClosedStrictThird (Alg k))
    (constant : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ e, FourierFiniteModelConstantCritical (Alg k) (e+3))
    (top : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ e, FourierFiniteEtaleAffineBinaryBound (Alg k) (e+2)) :
    Claim.fourierSupport (E.withGeometricRanks ι) :=
  geometricRanks_fourierSupport_of_planeProjection E ι fourier
    (fun k _ _ odd ↦ by
      have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
        (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
      intro T p _ _
      exact fourierPlaneProjectionComparison_of_closedStrictThird (Alg k) (plane k odd) p) constant top

end DimensionGrowth
