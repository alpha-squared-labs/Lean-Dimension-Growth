/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.GeometricKummerCoverMask
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierBoundaryCurveCutLevels
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointCharacterPullback

/-! Finite levels of the original additive coefficient on the quadratic
cover. The cover may split, even if the base fibre is geometrically integral. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier FourierConstructibleCurve
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def fourierIntegralLevel_pullback_nontrivial {k A B : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A]
    [CommRing B] [Nontrivial B] [Algebra k A] [Algebra k B]
    (φ : A →+* B) (base : ∀ x, φ (algebraMap k A x) = algebraMap k B x) (r : A) (s : B) (eq : φ r = s) (a : ℕ) :
    (arithmeticPullback (Spec.map (CommRingCat.ofHom φ)) (ModuleCat.{0} (Integral k))).obj
      ((fourierIntegralLevelDiagram (k := k) r).obj ⟨a⟩) ≅ (fourierIntegralLevelDiagram (k := k) s).obj ⟨a⟩ :=
  (fourierPullbackRestrictCoeff (modPow k a) (Spec.map (CommRingCat.ofHom φ))).app _ ≪≫
    (restrictCoeff _ (modPow k a)).mapIso (EndpointOrthogonality.characterPullback (universal k (ZMod (2^a))) φ base r s eq)

namespace Twists
variable {k : Type} [Field k] [Fintype k] {p n m : ℕ} (T : Twists k p n m)
  (z : Vec (Alg k) p) (w : Vec (Alg k) m)
local notation "Ω" => Alg k
local notation "S" => T.domain z
local notation "Y₀" => T.kummerCover.domain z
local notation "A" => fourierComponentRing S
local notation "B" => fourierComponentRing Y₀

omit [Fintype k] in
theorem kummerClosure_nontrivial (pt : (S).Nonempty) : Nontrivial (A) ∧ Nontrivial (B) := by
  obtain ⟨x,hx⟩ := pt
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (eval x (T.kummerUnitPolynomial z)) (by decide : 0<2)
  let y := Fin.snoc (α := fun _ : Fin (n+1) ↦ Ω) x r
  have hy : y ∈ Y₀ := by
    change Fin.init y ∈ S ∧ y (Fin.last n)^2 = _
    rw [show Fin.init y = x from Fin.init_snoc ..,show y (Fin.last n) = r from Fin.snoc_last ..]
    exact ⟨hx,hr.trans (T.kummerUnitPolynomial_eval z x)⟩
  exact ⟨(evaluation (S) ⟨x,zeroLocus_vanishingIdeal_le _ hx⟩).toRingHom.domain_nontrivial,
    (evaluation (Y₀) ⟨y,zeroLocus_vanishingIdeal_le _ hy⟩).toRingHom.domain_nontrivial⟩

def kummerClosure_integralLevel (pt : (S).Nonempty) (a : ℕ) :
    letI := (T.kummerClosure_nontrivial z pt).1
    letI := (T.kummerClosure_nontrivial z pt).2
    letI := ((algebraMap Ω (A)).comp (algebraMap k Ω)).toAlgebra
    letI := ((algebraMap Ω (B)).comp (algebraMap k Ω)).toAlgebra
    let π := Spec.map (CommRingCat.ofHom (T.kummerClosurePull z).toRingHom)
    let r := Ideal.Quotient.mk (vanishingIdeal Ω (S)) (T.phasePolynomial z w)
    let s := Ideal.Quotient.mk (vanishingIdeal Ω (Y₀)) (T.kummerCover.phasePolynomial z w)
    (arithmeticPullback π (ModuleCat.{0} (Integral k))).obj ((fourierIntegralLevelDiagram (k := k) r).obj ⟨a⟩) ≅
      (fourierIntegralLevelDiagram (k := k) s).obj ⟨a⟩ := by
  dsimp only
  letI := (T.kummerClosure_nontrivial z pt).1
  letI := (T.kummerClosure_nontrivial z pt).2
  letI := ((algebraMap Ω (A)).comp (algebraMap k Ω)).toAlgebra
  letI := ((algebraMap Ω (B)).comp (algebraMap k Ω)).toAlgebra
  exact fourierIntegralLevel_pullback_nontrivial (T.kummerClosurePull z).toRingHom
    (fun x ↦ (T.kummerClosurePull z).commutes (algebraMap k Ω x)) _ _ (T.kummerClosure_phase z w) a

/-- The two ways to impose the given constructible mask have isomorphic
geometric stalks at every precision, including over the closed boundary.
The isomorphisms here are individual geometric stalk isomorphisms. -/
theorem kummerClosure_cutStalks {b c : ℕ} (base : complexity (S) b) (cover : complexity (Y₀) c)
    (pt : (S).Nonempty) (a : ℕ) :
    letI := (T.kummerClosure_nontrivial z pt).1
    letI := (T.kummerClosure_nontrivial z pt).2
    letI := ((algebraMap Ω (A)).comp (algebraMap k Ω)).toAlgebra
    letI := ((algebraMap Ω (B)).comp (algebraMap k Ω)).toAlgebra
    let π := Spec.map (CommRingCat.ofHom (T.kummerClosurePull z).toRingHom)
    let r := Ideal.Quotient.mk (vanishingIdeal Ω (S)) (T.phasePolynomial z w)
    let s := Ideal.Quotient.mk (vanishingIdeal Ω (Y₀)) (T.kummerCover.phasePolynomial z w)
    let M := ModuleCat.{0} (Integral k)
    ∀ H H', FourierConstructibleStalks (fourierSchemeDomain (S) base) ((fourierIntegralLevelDiagram (k := k) r).obj ⟨a⟩) H →
      FourierConstructibleStalks (fourierSchemeDomain (Y₀) cover) ((fourierIntegralLevelDiagram (k := k) s).obj ⟨a⟩) H' →
      ∀ (L : Type) [Field L] [IsSepClosed L] (y : Spec (.of L) ⟶ Spec (.of (B))),
        Nonempty ((Scheme.pointSmallEtale y).sheafFiber.obj ((arithmeticPullback π M).obj H) ≅
          (Scheme.pointSmallEtale y).sheafFiber.obj H') := by
  intro π r s M H G hH hG L _ _ y
  let := (T.kummerClosure_nontrivial z pt).1
  let := (T.kummerClosure_nontrivial z pt).2
  let := ((algebraMap Ω (A)).comp (algebraMap k Ω)).toAlgebra
  let := ((algebraMap Ω (B)).comp (algebraMap k Ω)).toAlgebra
  let Q : _ ⥤ M := (Scheme.pointSmallEtale y).sheafFiber
  let cmp := arithmeticPullbackStalk π M y
  have mem : y default ∈ fourierSchemeDomain (Y₀) cover ↔ (y ≫ π) default ∈ fourierSchemeDomain (S) base := by
    rw [T.kummerClosure_mask z base cover]
    rfl
  by_cases inside : y default ∈ fourierSchemeDomain (Y₀) cover
  · let F := (fourierIntegralLevelDiagram (k := k) r).obj ⟨a⟩
    exact ⟨cmp.app H ≪≫ ((hH L (y ≫ π)).1 (mem.mp inside)).some ≪≫ (cmp.app F).symm ≪≫
      Q.mapIso (T.kummerClosure_integralLevel z w pt a) ≪≫ ((hG L y).1 inside).some.symm⟩
  · have x := ((hH L (y ≫ π)).2 (fun h ↦ inside (mem.mpr h))).of_iso (cmp.app H)
    exact ⟨x.iso ((hG L y).2 inside)⟩

end Twists
end DimensionGrowth
