/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenGeometricRank
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityPhaseCoordinatePullback
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitChartCompactLine
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ProperBaseChangeTheoremUnconditional

/-! The common geometric rank on full affine space equals the compact rank
on any prescribed compactification of the original polynomial coordinates. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MvPolynomial Module
namespace DimensionGrowth.Fourier
open EndpointOrthogonality EllipticArtinSchreier EtaleCompactSections EtaleLinearHom
  FourierConstructibleCurve ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

/-- Changing the interior coordinates in a compactification commutes with
extension by zero and cohomology, naturally in every coefficient sheaf. -/
private def interiorCompact {X Y B : Scheme.{0}} {p : X ⟶ B} {p' : Y ⟶ B}
    (V : TauCeti.Compactification p) (a : Y ⟶ X) [IsIso a] (h : a ≫ p = p')
    (L : Type) [CommRing L] (d : ℕ) :
    fourierCompactModuleFunctor V.j L d ≅ arithmeticPullback a (ModuleCat.{0} L) ⋙
      fourierCompactModuleFunctor (V.precomp a h).j L d := by
  have sq : IsPullback a (a ≫ V.j) V.j (𝟙 V.Xbar) := IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩
  let E := extensionByZero V.j L
  let pb := arithmeticPullback a (ModuleCat.{0} L)
  let J := extensionByZero (V.precomp a h).j L
  let H := fourierModuleCohomologyFunctor V.Xbar L d
  let e : E ≅ pb ⋙ J := E.rightUnitor.symm ≪≫
    Functor.isoWhiskerLeft E (EndpointOrthogonality.identityPullbackIso L V.Xbar).symm ≪≫ extensionByZeroArithmeticIso sq L
  exact Functor.isoWhiskerRight e H ≪≫ Functor.associator pb J H

variable {k : Type} [Field k] [Fintype k] {m : ℕ}
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "π" => Spec.map (CommRingCat.ofHom (MvPolynomial.C : Ω →+* Poly Ω m))

/-- Both dimension branches of the shared realization compute the same
inverse limit on the prescribed compactification of the polynomial scheme. -/
theorem geometricRanks_onAffineSpace (base : EtaleData) (odd : ringChar k ≠ 2) (P : Poly Ω m)
    (V : TauCeti.Compactification (π)) (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    (base.withGeometricRanks ι).rank (geometricPolynomialPhase Set.univ P) ψ 0 d =
      finrank Coeff ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
        (limit (fourierIntegralLevelDiagram (k := k) P ⋙ fourierCompactModuleFunctor V.j (Λ) d))) := by
  classical
  let U : Set (Vec Ω m) := Set.univ
  let I := vanishingIdeal Ω U
  let Q := fourierComponentRing U
  let φ : Poly Ω m →+* Q := Ideal.Quotient.mk I
  let M : ConstructiblePhaseModel (k := k) U (fun x ↦ eval x P) :=
    { inhabitedDomain := Set.univ_nonempty, locus := Set.univ, constructible := .univ,
      membership := fun _ ↦ Iff.rfl, phase := φ P, evaluation_eq := fun _ _ ↦ rfl }
  let : Nontrivial Q := (evaluation U
    ⟨_,zeroLocus_vanishingIdeal_le U M.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
  let := ((algebraMap Ω Q).comp (algebraMap k Ω)).toAlgebra
  have ideal : I = ⊥ := bot_unique fun f hf ↦
    MvPolynomial.funext fun x ↦ (hf x (Set.mem_univ _)).trans (map_zero _).symm
  have inj : Function.Injective φ := by rw [RingHom.injective_iff_ker_eq_bot,Ideal.mk_ker,ideal]
  have : IsIso (CommRingCat.ofHom φ) := (ConcreteCategory.isIso_iff_bijective _).mpr ⟨inj,Ideal.Quotient.mk_surjective⟩
  let a := Spec.map (CommRingCat.ofHom φ)
  have : IsIso a := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom φ)))
  have h : a ≫ (π) = Spec.algebraMap Ω Q := by change Spec.map _ ≫ Spec.map _ = _; rw [← Spec.map_comp]; rfl
  let V' := V.precomp a h
  have top : M.interiorOpen = ⊤ := by apply SetLike.ext'; exact interior_univ
  let j := M.interiorOpen.ι
  have : IsIso j := by change IsIso M.interiorOpen.ι; rw [top]; exact (Spec (.of Q)).topIso.isIso_hom
  let C := V'.precomp j rfl
  let T := fourierIntegralLevelDiagram (k := k) P
  let T' := fourierIntegralLevelDiagram (k := k) M.phase
  let pb := arithmeticPullback a (ModuleCat.{0} (Λ))
  let R := etaleModuleOpenRestriction j (Λ)
  let H := fourierCompactModuleFunctor V'.j (Λ) d
  let H' := fourierCompactModuleFunctor C.j (Λ) d
  let e : T ⋙ fourierCompactModuleFunctor V.j (Λ) d ≅ T' ⋙ H :=
    Functor.isoWhiskerLeft T (interiorCompact V a h (Λ) d) ≪≫ (Functor.associator T pb H).symm ≪≫
      Functor.isoWhiskerRight (phaseCoordinatePullback (k := k) φ (fun _ ↦ rfl) P M.phase rfl) H
  let e' : H ≅ R ⋙ H' := interiorCompact V' j rfl (Λ) d ≪≫
    Functor.isoWhiskerRight (arithmeticPullbackOpenRestriction (ModuleCat.{0} (Λ)) j) H'
  let eq := (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).mapIso
    (lim.mapIso (e ≪≫ Functor.isoWhiskerLeft T' e'))
  obtain ⟨low,high⟩ := M.geometricOpenModels_agree isOpen_univ
    Stacks.EtaleCohomology.properBaseChangeOverAlgClosed C odd ι ψ d
  let A := geometricPolynomialPhase U P
  have unit : ∀ x ∈ A.domain 0, A.unit 0 x = 1 := fun _ _ ↦ rfl
  by_cases small : affineDim U ≤ 1
  · rw [geometricRanks_low base ι A ψ 0 d small, geometricOpenRanks_eq base ι A ψ 0 d unit (M.toOpenPhaseModel isOpen_univ)]
    exact (low.some ≪≫ eq.symm).toLinearEquiv.finrank_eq
  · rw [geometricRanks_constructible base ι A ψ 0 d odd (lt_of_not_ge small) unit M]
    exact (high.some ≪≫ eq.symm).toLinearEquiv.finrank_eq

end DimensionGrowth.Fourier
