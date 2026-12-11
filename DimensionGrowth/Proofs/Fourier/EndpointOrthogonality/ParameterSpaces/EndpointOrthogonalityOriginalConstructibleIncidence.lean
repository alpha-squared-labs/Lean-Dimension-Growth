/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityScalarParameterSelector
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityConstructibleIncidenceConcentration
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalitySmallBoundaryShift

/-! Localization of the actual original compact module on the closed
free-coefficient incidence, for every bounded constructible endpoint mask. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality Deligne EtaleLinearHom EtaleCompactSections FourierConstructibleCurve
  EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
    (h l : Vec k n) (pair : Bool) (size : ∃ b, complexity E.openSet b)
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "S" => E.originalScalarDomain h pair
local notation "T" => E.scalarZeroSection ⁻¹' (S)
local notation "Q" => fourierComponentRing (S)
variable (D : Chart (Alg k) (t+2)) [Nontrivial (chartRing D)] (den : D.inequations=[])
    (eqs : chartEquations D=vanishingIdeal (Alg k) (E.scalarZeroSection ⁻¹' E.originalScalarDomain h pair))
local notation "P" => geometric (E.originalScalarPolynomial h l)
local notation "phase" => MvPolynomial.map (chartMap D) (E.freeVariablePolynomial h l)
local notation "bs" => Spec.map (CommRingCat.ofHom (chartMap D))
local notation "tree" => (canonicalSupportCut Ω (T) (2+n+1)).pull (bs)
local notation "π" => freeChartProjection D f
local notation "F" => fourierIntegralLevelDiagram (k:=k) (phase)
local notation "L" => ((tree).pull (π)).selector (Λ)
local notation "inc" => affineIncidenceInclusion D (E.freeCoefficientPolynomial h l)

include den eqs in
theorem originalScalarCompact_onParameterChart (pt : (S).Nonempty)
    (C : TauCeti.Compactification (affineChartStructuralMap D f)) (odd : ringChar k≠2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    Nonempty (E.originalScalarCompactModule h l pair size odd ι ψ d ≅
      (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
        (limit (((F) ⋙ (L)) ⋙ fourierCompactModuleFunctor C.j (Λ) d))) := by
  let : Nontrivial (Q) := (evaluation (S) ⟨_,zeroLocus_vanishingIdeal_le _ pt.choose_spec⟩).toRingHom.domain_nontrivial
  let : Algebra k (Q) := ((algebraMap Ω (Q)).comp (algebraMap k Ω)).toAlgebra
  let e := E.originalScalarChartRing h pair D den eqs
  let i := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  let v := Spec.map (CommRingCat.ofHom e.toRingHom)
  have iv : i ≫ v=𝟙 _ := by
    dsimp only [i,v]
    rw [←Spec.map_comp,←Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun p ↦ e.symm_apply_apply p))
  have vi : v ≫ i=𝟙 _ := by
    dsimp only [v,i]
    rw [←Spec.map_comp,←Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun p ↦ e.apply_symm_apply p))
  let eqv : Spec (.of (Q)) ≅ affineFreeChart D f := ⟨i,v,iv,vi⟩
  have : IsIso i := eqv.isIso_hom
  have : IsIso v := eqv.isIso_inv
  have base (r : Ω) : e.symm (MvPolynomial.C (chartMap D (MvPolynomial.C r))) = Ideal.Quotient.mk _ (MvPolynomial.C r) :=
    e.symm_apply_eq.mpr (E.originalScalarChartRing_base h pair D den eqs r).symm
  have w : i ≫ affineChartStructuralMap D f=Spec.algebraMap Ω (Q) := by
    unfold affineChartStructuralMap i
    rw [←Spec.map_comp,←Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext base))
  let C₀ := C.precomp i w
  let T₀ := fourierIntegralLevelDiagram (k:=k) (Ideal.Quotient.mk (vanishingIdeal Ω (S)) (P))
  let H := supportChartMap (S) (𝟙 _) ≫ E.scalarParameterProjection
  let c := canonicalSupportCut Ω (T) (2+n+1)
  have square : v ≫ H=(π) ≫ (bs) := by
    dsimp only [v,H,supportChartMap,scalarParameterProjection,freeChartProjection,Category.id_comp]
    simp only [Category.id_comp, Category.assoc, ←Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    change e (Ideal.Quotient.mk _ (E.scalarFramePolynomialEquiv.symm (MvPolynomial.C p)))=MvPolynomial.C (chartMap D p)
    exact (e.symm_apply_eq.mp (E.originalScalarChartRing_symm_basePoly h pair D den eqs p)).symm
  have ir : (c.pull H).selector (Λ) ⋙ arithmeticPullback v (ModuleCat.{0} (Λ)) ≅
      arithmeticPullback v (ModuleCat.{0} (Λ)) ⋙ (L) :=
    parameterTreeSquare v H (π) (bs) square c (Λ)
  have coord : (T₀ ⋙ (c.pull H).selector (Λ)) ⋙ arithmeticPullback v (ModuleCat.{0} (Λ)) ≅ (F) ⋙ (L) :=
    Functor.isoWhiskerLeft T₀ ir ≪≫ Functor.isoWhiskerRight (E.originalScalarChartTower h l pair D den eqs) (L)
  have j : v ≫ C₀.j=C.j := by change v ≫ i ≫ C.j=_;rw [←Category.assoc,vi,Category.id_comp]
  have all (x : Spec (.of (Q))) : x ∈ Set.range v := ⟨i x,congrArg (fun g : Spec (.of (Q)) ⟶ _ ↦ g x) iv⟩
  let b := compactTowerOnSupportedOpen v C₀.j (T₀ ⋙ (c.pull H).selector (Λ))
    (fun _ x outside ↦ (outside (all x)).elim) d
  refine ⟨(E.originalScalarCompact_onParameterTree h pair l size pt C₀ odd ι ψ d).some ≪≫
    (ModuleCat.extendScalars _).mapIso (lim.mapIso (b ≪≫ Functor.isoWhiskerRight coord _ ≪≫ ?_))⟩
  have cast {u z : affineFreeChart D f ⟶ C.Xbar} [IsOpenImmersion u] [IsOpenImmersion z] (a : u=z) :
      fourierCompactModuleFunctor u (Λ) d ≅ fourierCompactModuleFunctor z (Λ) d := by
    subst z
    exact Iso.refl _
  exact Functor.isoWhiskerLeft _ (cast j)

include den eqs in
theorem originalScalarCompact_exciseToIncidence (pt : (S).Nonempty)
    (C : TauCeti.Compactification (affineChartStructuralMap D f)) (odd : ringChar k≠2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ≠1) (d : ℕ) :
    Nonempty (E.originalScalarCompactModule h l pair size odd ι ψ d ≅
      (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit
        ((((F) ⋙ (L)) ⋙ arithmeticPullback (inc) (ModuleCat.{0} (Λ))) ⋙
          fourierCompactModuleFunctor ((inc) ≫ C.j).toImage (Λ) d))) :=
  ⟨(E.originalScalarCompact_onParameterChart h l pair size D den eqs pt C odd ι ψ d).some ≪≫
    E.constructibleChart_characterExcision h l D (tree) C odd d ι ψ nt⟩

local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "parameterInc" => affineIncidenceParameterInclusion D (E.freeCoefficientPolynomial h l)
local notation "closedProjection" => freeChartProjection (Z) f
local notation "closedTower" => fourierIntegralLevelDiagram (k:=k)
  (MvPolynomial.map (chartMap (Z)) (E.freeVariablePolynomial h l))
local notation "resTree" => (((tree).pull (parameterInc)).pull (closedProjection)).selector (Λ)

include den eqs in
/-- In all degrees at least 2f, integration of the original module lands in
the top relative tower of the same constructible cut on the closed incidence. -/
theorem originalScalarCompact_shiftToTop (pt : (S).Nonempty) [Nontrivial (chartRing (Z))]
    (C : TauCeti.Compactification (affineChartStructuralMap D f))
    (odd : ringChar k≠2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ≠1) (q : ℕ) :
    letI : Algebra Ω (chartRing (Z)) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
    ∀ (V : TauCeti.Compactification (Spec.algebraMap Ω (chartRing (Z)))),
    Nonempty (E.originalScalarCompactModule h l pair size odd ι ψ (2*f+q) ≅
      (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit
        ((((closedTower) ⋙ (resTree)) ⋙ chartCompactHigherImage (freeSpaceLineModel Ω (chartRing (Z)) f) (Λ) (2*f)) ⋙
          fourierCompactModuleFunctor V.j (Λ) q))) :=
  fun V ↦ ⟨(E.originalScalarCompact_onParameterChart h l pair size D den eqs pt C odd ι ψ (2*f+q)).some ≪≫
    ((E.constructibleChart_shiftToTop h l D (tree) C odd ι ψ nt V).2 q).some⟩

/-- Low-degree vanishing for the original polynomial on every bounded
constructible mask, including empty support and empty incidence. -/
theorem originalScalarCompact_constructible_low (odd : ringChar k≠2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ≠1) (d : ℕ) (hd : d<2*f) :
    IsZero (E.originalScalarCompactModule h l pair size odd ι ψ d) := by
  classical
  by_cases pt : (S).Nonempty
  · obtain ⟨G,gen⟩ := (vanishingIdeal Ω (T)).fg_of_isNoetherianRing
    let D : Chart Ω (t+2) := ⟨G.toList,[]⟩
    have eqs : chartEquations D=vanishingIdeal Ω (T) := by simpa [chartEquations,D] using gen
    have car : D.carrier=MvPolynomial.zeroLocus Ω (vanishingIdeal Ω (T)) := by
      rw [←gen,zeroLocus_span]
      ext z
      simp [D,Chart.carrier,aeval_eq_eval]
    obtain ⟨x,hx⟩ := pt
    let y := E.scalarFrameEquiv.symm x
    let a : Vec Ω f := front y
    let z : Vec Ω (t+2) := back y
    have ex : E.scalarLift a z=x := (E.scalarFrameEquiv_append a z).symm.trans
      ((congrArg E.scalarFrameEquiv (show Fin.append a z=y from Fin.append_castAdd_natAdd)).trans (E.scalarFrameEquiv.apply_symm_apply x))
    have hz : z ∈ (T) := (E.scalarLift_domain h l pair 0 z).mpr ((E.scalarLift_domain h l pair a z).mp (ex.symm ▸ hx))
    obtain ⟨φ,_⟩ := chartMap_point D z (car ▸ zeroLocus_vanishingIdeal_le (T) hz)
    let : Nontrivial (chartRing D) := φ.domain_nontrivial
    let : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
    let C := absoluteFreeChartModel D f
    let O := (canonicalSupportCut Ω (T) (2+n+1)).pull (Spec.map (CommRingCat.ofHom (chartMap D)))
    let e := (E.originalScalarCompact_onParameterChart h l pair size D rfl eqs ⟨x,hx⟩ C odd ι ψ d).some
    cases subsingleton_or_nontrivial (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l))) with
    | inl trivial =>
      exact (E.constructibleChart_emptyIncidence h l D O C odd ι ψ nt d).of_iso e
    | inr live =>
      let V := absoluteChartParameterModel (incidenceChart D (E.freeCoefficientPolynomial h l))
      exact ((E.constructibleChart_shiftToTop h l D O C odd ι ψ nt V).1 d hd).of_iso e
  · rw [originalScalarCompactModule,geometricPolynomialCompactModule,dite_eq_right pt]
    exact isZero_zero _

end DimensionGrowth.Endpoint
