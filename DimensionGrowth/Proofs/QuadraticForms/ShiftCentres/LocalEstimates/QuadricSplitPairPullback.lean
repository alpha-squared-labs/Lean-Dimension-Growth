/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitSpanDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugatePlanePair
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces

/-! Transport of both marked flags, their common trace, and the full
endpoint open under an invertible original residue-field change of frame. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem SplitQuadricEndpointPair.changeFrame {k : Type} [Field k] [IsGalois k (Alg k)] {n R : ℕ}
    {F : Poly k n} {A S : Submodule (Alg k) (Vec (Alg k) n)} {H : Submodule k (Vec k n)}
    (p : SplitQuadricEndpointPair (geometric F) A S (baseSpace H) R)
    (J : Vec k n ≃ₗ[k] Vec k n) :
    let P := (J.toLinearMap.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
    let G := linearPullback J.toLinearMap F
    let H₀ := H.comap J.toLinearMap
    ∃ q : SplitQuadricEndpointPair (geometric G) (A.comap P) (S.comap P) (baseSpace H₀) R,
      quadricMarkedEndpointOpen (geometric G) (A.comap P) (S.comap P) (baseSpace H₀) R (some q) =
        P ⁻¹' quadricMarkedEndpointOpen (geometric F) A S (baseSpace H) R (some p) := by
  intro P G H₀
  have sur : Function.Surjective P := geometricQuotient_surjective J.toLinearMap J.surjective
  have inj : Function.Injective (fun U : Submodule (Alg k) (Vec (Alg k) n) ↦ U.comap P) :=
    Submodule.comap_injective_of_surjective sur
  have hc := baseSpace_quotientComap J.toLinearMap J.surjective H
  change baseSpace H₀=(baseSpace H).comap P at hc
  have fg : geometric G=linearPullback P (geometric F) := linearPullback_baseChange _ _ _
  have size (U : Submodule (Alg k) (Vec (Alg k) n)) : finrank (Alg k) (U.comap P)=finrank (Alg k) U := by
    have rank := P.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun] at rank
    have ker : finrank (Alg k) P.ker=0 := by omega
    exact ((quotientComap_finrank P sur U).symm.trans (by rw [ker,Nat.add_zero]))
  have values (x v) : eval x (polar (geometric G) v)=eval (P x) (polar (geometric F) (P v)) := by
    rw [fg,polar_linearPullback,eval_linearPullback]
  have stable (U : Submodule (Alg k) (Vec (Alg k) n))
      (st : ∀ σ : Alg k ≃ₐ[k] Alg k, extendVec (n:=n) σ.toRingHom '' (U : Set _) = (U : Set _))
      (σ : Alg k ≃ₐ[k] Alg k) :
      extendVec (n:=n) σ.toRingHom '' (U.comap P : Set _) = (U.comap P : Set _) := by
    let W := planeFieldPoints k U
    have eq : U.comap P=baseSpace (W.comap J.toLinearMap) := by
      rw [baseSpace_quotientComap J.toLinearMap J.surjective W,
        show baseSpace W=U from baseSpace_of_galoisStable U st]
    rw [eq]
    exact congrArg SetLike.coe (geometricPlaneAction_baseSpace σ _)
  let q : SplitQuadricEndpointPair (geometric G) (A.comap P) (S.comap P) (baseSpace H₀) R := {
    rankFour := p.rankFour
    radicalRank := (size A).trans p.radicalRank
    otherRadical := p.otherRadical.comap P
    otherSpan := p.otherSpan.comap P
    distinctSpans := fun eq ↦ p.distinctSpans (inj eq)
    otherFlag := by rw [hc,fg];exact normalFlag_surjectivePullback P sur p.otherFlag
    otherWidth := by rw [size,p.otherWidth]
    otherRadicalRank := (size _).trans p.otherRadicalRank
    otherPositive := by
      obtain ⟨d,hd,x,hx,nz⟩ := p.otherPositive
      obtain ⟨v,rfl⟩ := sur d
      obtain ⟨z,rfl⟩ := sur x
      exact ⟨v,hd,z,hc ▸ hx,(values z v).trans_ne nz⟩
    first := p.first.comap P
    second := p.second.comap P
    distinctFactors := fun eq ↦ p.distinctFactors (inj eq)
    firstHyperplane := by rw [size,p.firstHyperplane]
    secondHyperplane := by rw [size,p.secondHyperplane]
    firstOff := fun eq ↦ p.firstOff (inj (eq.trans hc))
    secondOff := fun eq ↦ p.secondOff (inj (eq.trans hc))
    firstNormal := Submodule.comap_mono p.firstNormal
    secondNormal := Submodule.comap_mono p.secondNormal
    firstFactor := fun a ha x hx ↦ (values x a).trans (p.firstFactor _ ha _ hx)
    secondFactor := fun a ha x hx ↦ (values x a).trans (p.secondFactor _ ha _ hx)
    sameSection := by rw [hc,←Submodule.comap_inf,←Submodule.comap_inf,p.sameSection]
    firstStable := stable _ p.firstStable
    secondStable := stable _ p.secondStable }
  refine ⟨q,?_⟩
  ext x
  change (x∉baseSpace H₀ ∧ x∉p.first.comap P ∧ x∉p.second.comap P) ↔ _
  rw [hc]
  rfl

end DimensionGrowth
