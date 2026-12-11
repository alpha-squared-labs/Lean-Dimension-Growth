/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiRegularCompactExcision
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityConstructibleDenseInterior
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.GeometricWeightedPolynomialFibre

/-! Unconditional open/closed rank subadditivity on the actual additive
and quadratically twisted towers of any constructible phase. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MvPolynomial
namespace DimensionGrowth.ConstructiblePhaseModel
open BettiPhaseGraph EndpointOrthogonality EtaleLinearHom EtaleCompactSections KummerSign FourierConstructibleCurve
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k]
local notation "Λ" => Integral k

private theorem cutExcision {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j]
    (D : ℕᵒᵖ ⥤ ModSheaf X (Λ)) (L : ModSheaf X (Λ) ⥤ ModSheaf X (Λ)) [L.Additive] (S : Set X)
    (supp : ∀ F, FourierConstructibleStalks S F (L.obj F))
    (lc : ∀ n : ℕ, (D.obj (op n)).IsLocallyConstantIn _ (fun E ↦ Nonempty (E ≅ regularLevelModule k n)))
    (lift : ∀ n : ℕ, ∃ s, D.map (homOfLE n.le_succ).op ≫ s = (2:ℕ) • 𝟙 _)
    (ann : ∀ n : ℕ, 2^n • 𝟙 (D.obj (op n)) = 0) (U : Y.Opens)
    (fin : ∀ a q : ℕ, let G := (D ⋙ L ⋙ extensionByZero j (Λ)).obj (op a)
      Finite (moduleCohomology G q) ∧ Finite (moduleCohomology (openLocalization U.ι G).X₁ q))
    (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    FiniteCompactExcision (D ⋙ L ⋙ extensionByZero j (Λ)) U d ι ψ := by
  have : (extensionByZero j (Λ)).Additive := (extensionByZeroAdjunction j).left_adjoint_additive
  exact regularCompactExcision _ (regularOrZero_extension (D ⋙ L) j (regularOrZero_cut D L S supp lc lift))
    (fun i ↦ coefficientAnnihilator_map (L ⋙ extensionByZero j (Λ)) (ann i.unop)) U d
    (fun i ↦ (fin i.unop d).1) (fun i q ↦ (fin i.unop q).2) ι ψ

variable {n : ℕ} {S : Set (Vec (Alg k) n)} {u v : Vec (Alg k) n → Alg k}
    (P : ConstructiblePhaseModel (k := k) S v)
local notation "Ω" => Alg k
local notation "A" => fourierComponentRing S
local notation "base" B:arg => ((algebraMap Ω B).comp (algebraMap k Ω)).toAlgebra

theorem additiveCompactExcision (C : TauCeti.Compactification (Spec.algebraMap Ω (A))) (U : C.Xbar.Opens)
    (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    letI : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S P.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
    letI := base (A)
    FiniteCompactExcision (fourierIntegralLevelDiagram (k := k) P.phase ⋙ P.cut ⋙ extensionByZero C.j (Λ)) U d ι ψ := by
  let : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S P.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
  let := base (A)
  apply cutExcision C.j _ P.cut P.locus P.cut_stalks (regularLevel_locallyConstant P.phase)
    (phaseLevel_doubleLift P.phase) (fourierIntegralLevelDiagram_annihilator P.phase) U _ d ι ψ
  intro a q
  have h := P.additiveCompactLevel_finite C a q
  exact ⟨h.1,h.2 U⟩

theorem compactModule_finite (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    Module.Finite Coeff (P.compactModule odd ι ψ d) := by
  let : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S P.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
  let : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  let := base (A)
  let C := (fourierAmbientCoverModel (k := k) (K := Ω) P.phase).base
  exact (P.additiveCompactExcision C ⊤ d ι ψ).2.1

variable (U : ConstructiblePhaseModel (k := k) S u) (nz : ∀ x ∈ S, u x ≠ 0) (odd : ringChar k ≠ 2)
local notation "B" => U.unitChart
local notation "loc" => algebraMap (A) (B)
local notation "D" => signedTower (k := k) (loc P.phase) (loc U.phase) (U.unitChartEtale odd nz)

theorem signedCompactExcision (C : TauCeti.Compactification (Spec.algebraMap Ω (B))) (W : C.Xbar.Opens)
    (d : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    letI := U.unitChart_nontrivial nz
    letI := base (B)
    FiniteCompactExcision ((D) ⋙ U.unitChartCut ⋙ extensionByZero C.j (Λ)) W d ι ψ := by
  let := U.unitChart_nontrivial nz
  let := base (B)
  have nz₂ : (2 : Ω) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)
  let T := tensorCoefficientRight (signSheaf (loc U.phase) (U.unitChartEtale odd nz) (Λ))
  apply cutExcision C.j (D) U.unitChartCut U.unitChartLocus U.unitChartCut_stalks
    (signedLevel_locallyConstant (loc P.phase) Ω nz₂.isUnit (loc U.phase) (U.unitChartEtale odd nz)
      (IsLocalization.Away.algebraMap_isUnit U.phase)) _ (fun a ↦ coefficientAnnihilator_map T
        (fourierIntegralLevelDiagram_annihilator (loc P.phase) a)) W _ d ι ψ
  · intro n
    obtain ⟨s,hs⟩ := phaseLevel_doubleLift (k := k) (loc P.phase) n
    refine ⟨T.map s,?_⟩
    change T.map ((fourierIntegralLevelDiagram (k := k) (loc P.phase)).map (homOfLE n.le_succ).op) ≫ T.map s = _
    rw [← T.map_comp,hs,T.map_nsmul,T.map_id]
    rfl
  · intro a q
    have h := P.signedCompactLevel_finite U nz odd C a q
    exact ⟨h.1,h.2 W⟩

theorem signCompactModule_finite (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    Module.Finite Coeff (P.signCompactModule U nz odd ι ψ d) :=
  (P.signedCompactExcision U nz odd (U.unitCompactification odd) ⊤ d ι ψ).2.1

end DimensionGrowth.ConstructiblePhaseModel

namespace DimensionGrowth.BettiPhaseGraph
open scoped ZeroObject
open EllipticArtinSchreier
variable {k : Type} [Field k] [Fintype k] {n : ℕ}

/-- Every summand of the remaining polynomial Betti estimate is a
finite-dimensional vector space, including the empty and curve branches. -/
theorem weightedPolynomialCompact_finite (S : Set (Vec (Alg k) n)) (P Q : Poly (Alg k) n)
    (cx : ∃ b, complexity S b) (nz : ∀ x ∈ S, eval x Q ≠ 0) (odd : ringChar k ≠ 2)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    Module.Finite Coeff (geometricWeightedPolynomialCompactModule S P Q cx nz odd ι ψ d) := by
  classical
  unfold geometricWeightedPolynomialCompactModule
  by_cases one : ∀ x ∈ S, eval x Q = 1
  · rw [dite_eq_left one]
    by_cases pt : S.Nonempty
    · let M := polynomialConstructibleModel S P cx pt
      let : Module.Finite Coeff (M.compactModule odd ι ψ d) := M.compactModule_finite odd ι ψ d
      exact Module.Finite.equiv (geometricPolynomialCompactModule_onConstructibleModel S P cx pt odd ι ψ d).some.symm.toLinearEquiv
    · rw [geometricPolynomialCompactModule,dite_eq_right pt]
      have : Subsingleton ↑(0 : ModuleCat.{0} Coeff) := ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
      infer_instance
  · rw [dite_eq_right one]
    let pt := inhabited_of_nontrivialUnit S Q one
    exact (polynomialConstructibleModel S P cx pt).signCompactModule_finite (polynomialConstructibleModel S Q cx pt) nz odd ι ψ d

end DimensionGrowth.BettiPhaseGraph
