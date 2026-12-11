/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitFreeSpaceRegularAction
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactHigherRestriction
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagramComparison

/-! Specialization on a full unit chart, after the inverse limit of the
true regular coefficient diagram on the original polynomial scheme. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R L : Type} [CommRing R] [CommRing L] (h : R →+* L)
    {X B : Scheme.{0}} {p : X ⟶ B} (C : TauCeti.Compactification p)
    (F : ModSheaf X L) (d : ℕ)

/-- The finite-level fixed scalar descends to the actual compact image
over the common integral coefficient ring. -/
theorem compactHigher_fixed_restrict (r : R) (fix : h r • 𝟙 ((chartCompactHigherImage C L d).obj F) = 𝟙 _) :
    r • 𝟙 ((chartCompactHigherImage C R d).obj ((restrictCoeff X h).obj F)) = 𝟙 _ := by
  let N := (chartCompactHigherImage C L d).obj F
  let P := restrictCoeff B h
  have scalar : P.map (h r • 𝟙 N) = r • 𝟙 (P.obj N) := by
    apply Sheaf.hom_ext
    ext V x
    rfl
  have fixed : r • 𝟙 (P.obj N) = 𝟙 _ := by rw [← scalar,fix,P.map_id]
  exact fixedScalarUnderIso ((compactHigherRestrictCoefficients h C d).app F) r fixed

open EllipticArtinSchreier in
/-- Integral linear realization of a compact phase diagram on which the additive
group fixes each finite precision. -/
theorem regularPhase_specialization {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    (t : A) {S : Scheme.{0}} {f : Spec (.of A) ⟶ S} (V : TauCeti.Compactification f) (j : ℕ)
    (fixed : ∀ (b : ℕ) (z : k), universal k (ZMod (2^b)) z •
      𝟙 ((chartCompactHigherImage V (Level k b) j).obj (levelSheaf t (finiteEtale_fibre k A t).1 b)) = 𝟙 _)
    (H : ModSheaf S (Integral k) ⥤ ModuleCat.{0} (Integral k)) [H.Linear (Integral k)]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
      (limit (fourierIntegralLevelDiagram (k := k) t ⋙ chartCompactHigherImage V (Integral k) j ⋙ H))) := by
  let T := fourierIntegralLevelDiagram (k := k) t ⋙ chartCompactHigherImage V (Integral k) j ⋙ H
  obtain ⟨z,hz⟩ := AddChar.ne_one_iff.mp nt
  let r := universal k ℤ_[2] z
  have moved : specialize k ι ψ r ≠ 1 := by
    change specialize k ι ψ (universal k ℤ_[2] z) ≠ 1
    rw [specialize_universal]
    intro eq
    exact hz (by simpa only [twoAdicLift_apply,map_one] using congrArg ι eq)
  apply extendScalars_zero_of_fixedScalar _ _ moved
  intro x
  apply Concrete.limit_ext T
  intro b
  refine ((limit.π T b).hom.map_smul r x).trans ?_
  let F := levelSheaf t (finiteEtale_fibre k A t).1 b.unop
  have hfixed : modPow k b.unop r • 𝟙 ((chartCompactHigherImage V (Level k b.unop) j).obj F) = 𝟙 _ := by
    rw [show modPow k b.unop r = universal k (ZMod (2^b.unop)) z from change_universal k _ z]
    exact fixed b.unop z
  let Q := (chartCompactHigherImage V (Integral k) j).obj ((fourierIntegralLevelDiagram (k := k) t).obj b)
  have qfix : r • 𝟙 Q = 𝟙 Q := compactHigher_fixed_restrict (modPow k b.unop) V F j r hfixed
  have hH := congrArg H.map qfix
  rw [CategoryTheory.Functor.map_smul, H.map_id] at hH
  exact ConcreteCategory.congr_hom hH (limit.π T b x)

section Realizations
open EllipticArtinSchreier
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    (t : A) {S : Scheme.{0}} {v : Spec (.of A) ⟶ S} (V : TauCeti.Compactification v)
local notation "Λ" => Integral k
local notation "T" => fourierIntegralLevelDiagram (k := k) t

/-- Vanishing of every linear module realization after the true integral limit. -/
def RegularPhaseSpecializes : Prop := ∀ (d : ℕ) (H : ModSheaf S (Λ) ⥤ ModuleCat.{0} (Λ))
    [H.Linear (Λ)] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ), ψ ≠ 1 →
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
      (limit ((T) ⋙ chartCompactHigherImage V (Λ) d ⋙ H)))

/-- Vanishing of the specialized limit of geometric compact-image stalks. -/
def RegularPhaseStalksSpecialize : Prop := ∀ (d : ℕ) (x : S)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ), ψ ≠ 1 →
    IsZero ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
      (limit ((T) ⋙ chartCompactHigherImage V (Λ) d ⋙
        (Scheme.pointSmallEtale (geometricPoint x)).sheafFiber (A := ModuleCat.{0} (Λ)))))

theorem RegularPhaseFixed.specializes (h : RegularPhaseFixed (k := k) t V) :
    RegularPhaseSpecializes (k := k) t V :=
  fun d H _ ↦ regularPhase_specialization t V d (fun b z ↦ h b d z) H

theorem RegularPhaseSpecializes.stalks (h : RegularPhaseSpecializes (k := k) t V) :
    RegularPhaseStalksSpecialize (k := k) t V := by
  intro d x
  let P := Scheme.pointSmallEtale (geometricPoint x)
  let := moduleSheafFibreLinear (Λ) P
  exact h d (P.sheafFiber (A := ModuleCat.{0} (Λ)))

end Realizations

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
open EllipticArtinSchreier
attribute [local instance] chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
    (h l : Vec k n) (D : Chart (Alg k) (t+2)) (odd : ringChar k ≠ 2) (i : Fin f)
local notation "U" => unitChart D (E.freeCoefficientPolynomial h l) i
local notation "R" => chartRing (U)
local notation "B" => Spec (.of (R))
local notation "v" => freeChartProjection (U) f
local notation "P" => MvPolynomial.map (chartMap (U)) (E.freeVariablePolynomial h l)
local notation "Λ" => Integral k
variable [Nontrivial (chartRing (unitChart D (E.freeCoefficientPolynomial h l) i))]
include odd in

/-- On the entire chart the given coefficient transitions, compact higher
images, and any linear module-valued functor specialize to zero at every
nontrivial additive character after taking the true inverse limit. -/
theorem unitChart_freeSpace_specialization :
    ∃ C : TauCeti.Compactification (v), RegularPhaseSpecializes (k := k) (S := (B)) («v» := (v)) (P) C := by
  obtain ⟨C,fix⟩ := E.unitChart_freeSpaceRegular_action h l D odd i
  exact ⟨C,RegularPhaseFixed.specializes (k := k) (A := Poly (R) f) (S := (B)) («v» := (v)) (P) C fix⟩

include odd in
/-- At every geometric point the prescribed specialization of the inverse
limit of the genuine compact-image stalks vanishes. -/
theorem unitChart_freeSpace_stalk_specialization :
    ∃ C : TauCeti.Compactification (v), RegularPhaseStalksSpecialize (k := k) (S := (B)) («v» := (v)) (P) C := by
  obtain ⟨C,hC⟩ := E.unitChart_freeSpace_specialization h l D odd i
  exact ⟨C,RegularPhaseSpecializes.stalks (k := k) (A := Poly (R) f) (S := (B)) («v» := (v)) (P) C hC⟩

end DimensionGrowth.Endpoint
