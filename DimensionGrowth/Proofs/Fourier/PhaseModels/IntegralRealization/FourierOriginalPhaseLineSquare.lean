/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalParameterCell

/-! Recover the genuine last-coordinate projection from an original
cartesian cell over the parameter component. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)

section Last
variable {R S : Type} [CommRing R] [CommRing S] {p : ℕ} (φ : Poly R p →+* S)
local notation "stem" => (rename (R:=R) (Fin.castSucc : Fin p → Fin (p+1))).toRingHom

/-- Evaluate the original parameter coordinates by φ and keep the last
variable as the free phase variable. -/
def originalPhaseLineMap : Poly R (p+1) →+* Polynomial S :=
  eval₂Hom (Polynomial.C.comp (φ.comp MvPolynomial.C))
    (Fin.lastCases Polynomial.X (fun i ↦ Polynomial.C (φ (X i))))

private theorem phaseLineStem : (originalPhaseLineMap φ).comp (stem) = Polynomial.C.comp φ := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [originalPhaseLineMap]
  · intro i
    simp [originalPhaseLineMap]

/-- Taking the full relative affine line commutes with this specialization
of the original parameters. -/
theorem originalPhaseLine_square : IsPullback (sp (originalPhaseLineMap φ))
    (sp (Polynomial.C : S →+* Polynomial S)) (sp (stem)) (sp φ) := by
  apply isPullback_SpecMap_of_isPushout
  refine IsPushout.mk' (CommRingCat.hom_ext (phaseLineStem φ)) ?_ ?_
  · intro V m n a b
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext'
    · exact congrArg CommRingCat.Hom.hom b
    · have eq := congrArg (fun z : CommRingCat.of (Poly R (p+1)) ⟶ V ↦ z.hom (X (Fin.last p))) a
      change m.hom ((originalPhaseLineMap φ) _) = n.hom ((originalPhaseLineMap φ) _) at eq
      simpa [originalPhaseLineMap] using eq
  · intro V m n eq
    let f := Polynomial.eval₂RingHom n.hom (m.hom (X (Fin.last p)))
    refine ⟨CommRingCat.ofHom f,?_,?_⟩
    · apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro c
        have e := congrArg (fun a : CommRingCat.of (Poly R p) ⟶ V ↦ a.hom (C c)) eq
        change m.hom (rename Fin.castSucc (C c)) = n.hom (φ (C c)) at e
        change f ((originalPhaseLineMap φ) (C c)) = _
        simpa [f,originalPhaseLineMap] using e.symm
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · change f ((originalPhaseLineMap φ) (X (Fin.last p))) = _
          simp [f,originalPhaseLineMap]
        · have e := congrArg (fun a : CommRingCat.of (Poly R p) ⟶ V ↦ a.hom (X j)) eq
          change m.hom (rename Fin.castSucc (X j)) = n.hom (φ (X j)) at e
          change f ((originalPhaseLineMap φ) (X j.castSucc)) = _
          simpa [f,originalPhaseLineMap] using e.symm
    · apply CommRingCat.hom_ext
      exact RingHom.ext (fun _ ↦ Polynomial.eval₂_C ..)
end Last

section Original
variable {b p n : ℕ} (s : IntegralPatternFormat b) (a : Finset (Fin s.1.val)) {K : Type} [Field K]
  (θ : IntegralPatternRing (p+n+2) b s →+* K) (Q : PrimeSpectrum (Poly K p)) (h : Poly K p)
local notation "rows" => IntegralPatternRing (p+n+2) b s
local notation "c₀" => Ideal.Quotient.mk Q.asIdeal h
local notation "baseRing" => Localization.Away (c₀)
local notation "keep" => integralSignedGraphPhaseIndices p n
local notation "weight" => integralSignedGraphWeightIndex p n
local notation "stem" => (rename (R:=rows) (Fin.castSucc : Fin p → Fin (p+1))).toRingHom
local notation "η" => Polynomial.mapRingHom (algebraMap (Poly K p ⧸ Q.asIdeal) (baseRing))
local notation "β" => phaseRootModelMap (MvPolynomial.map (σ:=Fin (p+1)) θ) Q (η)
local notation "π" => Spec.map (CommRingCat.ofHom (Polynomial.C : baseRing →+* Polynomial (baseRing)))

abbrev originalComponentParameterMap : Poly (rows) p →+* baseRing :=
  (algebraMap _ (baseRing)).comp ((Ideal.Quotient.mk Q.asIdeal).comp (MvPolynomial.map θ))
local notation "φ" => originalComponentParameterMap s θ Q h
local notation "newProj" => integralSignedCellProjection s a (weight) (keep)
local notation "oldProj" => integralSignedCellProjection s a (weight) (integralSignedGraphParameterIndex p n)

private theorem parameterLine_eq : originalPhaseLineMap (φ) = (β) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [originalPhaseLineMap,phaseRootModelMap,lastPhasePolynomial,originalComponentParameterMap,finSuccEquiv_apply]
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [originalPhaseLineMap,phaseRootModelMap,lastPhasePolynomial,finSuccEquiv_X_zero]
    · have rot : finRotate (p+1) j.castSucc = j.succ := finRotate_of_lt j.isLt
      simp [originalPhaseLineMap,phaseRootModelMap,lastPhasePolynomial,originalComponentParameterMap,rot,finSuccEquiv_X_succ]

private theorem forgetPhase_projection : (newProj) ≫ sp (stem) = (oldProj) := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · intro c
    simp
  · intro i
    simp [integralSignedGraphPhaseIndices]

/-- The canonical affine cell of the phase model is also exactly the
original cell over the chosen parameter open, with the phase forgotten. -/
theorem originalParameterCell_parameterSquare : IsPullback (sp (originalParameterCellInclusion s a θ Q h))
    ((sp (originalParameterCellMap s a θ Q h)) ≫ π) (oldProj) (sp (φ)) := by
  have sq := originalPhaseLine_square (φ)
  rw [parameterLine_eq s θ Q h] at sq
  rw [← forgetPhase_projection s a]
  exact (originalParameterCell_square s a θ Q h).paste_vert sq

end Original
end DimensionGrowth.Fourier
