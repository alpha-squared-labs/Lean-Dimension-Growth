/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityConstructibleChartClosure
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOriginalIncidenceResidualProjection
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedClosedCompact

/-! Realize the geometric compact module of an arbitrary constructible
mask on its ambient closed chart, using its own canonical selector. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.EndpointOrthogonality
open Deligne EtaleCompactSections EtaleLinearHom FourierConstructibleCurve
  EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] Endpoint.chartCoefficientAlgebra
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {m : ℕ}
local notation "Ω" => Alg k
local notation "Λ" => Integral k
variable (D : Chart (Alg k) m) [Nontrivial (chartRing D)] (S : Set (Vec (Alg k) m))
    (den : D.inequations = []) (inside : S ⊆ D.carrier) (P : Poly (Alg k) m) (cx : ∃ b, complexity S b)
local notation "sp" g:arg => Spec.map (CommRingCat.ofHom g)
local notation "C₀" => canonicalSupportCut Ω S (m+1)
local notation "tree" => (C₀).pull (sp (chartMap D))
local notation "phase" => fourierIntegralLevelDiagram (k := k) (chartMap D P)
local notation "q₀" => Ideal.Quotient.mk (vanishingIdeal Ω S)

include den inside in
/-- All precision maps are retained when realizing the independently
defined compact module on the chart, also when its mask is empty. -/
theorem constructibleChartCompactModule
    (C : TauCeti.Compactification (sp ((chartMap D).comp MvPolynomial.C)))
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    Nonempty (geometricPolynomialCompactModule S P cx odd ι ψ d ≅
      (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj (limit
        (((phase) ⋙ (tree).selector (Λ)) ⋙ fourierCompactModuleFunctor C.j (Λ) d))) := by
  classical
  by_cases pt : S.Nonempty
  · letI : Nontrivial (fourierComponentRing S) :=
      (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S pt.choose_spec⟩).toRingHom.domain_nontrivial
    letI := ((algebraMap Ω (fourierComponentRing S)).comp (algebraMap k Ω)).toAlgebra
    let h := constructibleChartClosureMap D S den inside
    let c := sp h
    haveI : IsClosedImmersion c := IsClosedImmersion.spec_of_surjective _ (constructibleChartClosureMap_surjective D S den inside)
    have poly (p : Poly (Alg k) m) : h (chartMap D p) = (q₀) p := constructibleChartClosureMap_poly D S den inside p
    have fac : c ≫ (sp (chartMap D)) = sp (q₀) := by
      rw [←Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext poly))
    have hf : c ≫ (sp ((chartMap D).comp MvPolynomial.C)) = Spec.algebraMap Ω (fourierComponentRing S) := by
      rw [←Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (fun x ↦ poly (MvPolynomial.C x))))
    let K := stacksCompactification C
    haveI : QuasiCompact (sp ((chartMap D).comp MvPolynomial.C)) :=
      inferInstanceAs (QuasiCompact (Spec.map _))
    let K' := K.restrictClosed c
    let V := TauCeti.Compactification.ofHom K'.immersion K'.toBase (f := Spec.algebraMap Ω (fourierComponentRing S))
      (K'.obj.hom.w.trans hf)
    let H := fourierCompactModuleFunctor V.j (Λ) d
    let M := polynomialConstructibleModel S P cx pt
    have cuts : ((tree).pull c).selector (Λ) = M.cut := by
      change _ = M.phaseChartSelector (R := Λ) (𝟙 _)
      rw [M.phaseChartSelector_eq _ cx.choose_spec]
      change _ = ((C₀).pull (supportChartMap S (𝟙 _))).selector (Λ)
      rw [OpenClosedCut.pull_comp,fac,supportChartMap,Category.id_comp]
    let ec := (tree).selectorBaseChange c (Λ) ≪≫ Functor.isoWhiskerLeft _ (eqToIso cuts)
    let ep := phaseCoordinatePullback (k := k) h (fun x ↦ poly (MvPolynomial.C (algebraMap k Ω x)))
      (chartMap D P) ((q₀) P) (poly P)
    let closed := Fourier.selectedClosedCompactIso c (tree) (constructibleChartClosure_contains D S den inside cx)
      (phase) _ K d
    let e := closed ≪≫ Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft (phase) ec ≪≫ Functor.isoWhiskerRight ep M.cut) H
    exact ⟨(geometricPolynomialCompactModule_onConstructibleModel S P cx pt odd ι ψ d).some ≪≫
      M.compactModuleOnModel_of_curveBaseChange properCurveBaseChange V odd ι ψ d ≪≫
      (ModuleCat.extendScalars _).mapIso (lim.mapIso e.symm)⟩
  · have empty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp pt
    have vanish : (C₀).support = ∅ :=
      canonicalSupportCut_eq S cx ∅ Topology.IsConstructible.empty (fun x ↦ by simp [empty])
    have support : (tree).support = ∅ := by rw [OpenClosedCut.support_pull,vanish]; rfl
    let F := (phase) ⋙ (tree).selector (Λ)
    let H := fourierCompactModuleFunctor C.j (Λ) d
    have hz (a : ℕᵒᵖ) : IsZero (F.obj a) := geometricStalks_conservative.isZero_iff.mpr (fun x ↦
      (((tree).selector_stalks (Λ) ((phase).obj a)) _ (geometricPoint x)).2 (by simp [support]))
    have zero : IsZero (F ⋙ H) := (Functor.isZero_iff _).mpr (fun a ↦ H.map_isZero (hz a))
    rw [geometricPolynomialCompactModule,dite_eq_right pt]
    exact ⟨((ModuleCat.extendScalars (specialize k ι ψ)).map_isZero ((limit.isLimit _).isZero_pt zero)).isoZero.symm⟩

end DimensionGrowth.EndpointOrthogonality
