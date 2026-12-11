/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreReductionTests

/-! Simultaneous equations and an inequation for a frame, subject to the
absence of an algebraic counterexample to its defining identity. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem spectrumChartPoint {R k : Type} [CommRing R] [Field k] (φ : R →+* k)
    (T : PrimeSpectrum.ConstructibleSetData R) :
    (⟨RingHom.ker φ,RingHom.ker_isPrime _⟩ : PrimeSpectrum R)∈T.toSet ↔
      ∃ U∈T,(∀ i,φ (U.g i)=0) ∧ φ U.f≠0 := by
  simp [PrimeSpectrum.ConstructibleSetData.toSet,PrimeSpectrum.BasicConstructibleSetData.toSet,
    PrimeSpectrum.mem_zeroLocus,Set.range_subset_iff,RingHom.mem_ker,and_left_comm]

/-- Finitely many coefficient tests preserve existence of a frame with
one open condition such that none of the proposed counterexamples occurs.
The inner equations and inequation may depend polynomially on the frame. -/
theorem chartWithoutCounterexample_reductionTests {R : Type} [CommRing R] {n m s t : ℕ}
    (u : Poly R n) (G : Fin s → Poly R n) (v : Poly (Poly R n) m) (W : Fin t → Poly (Poly R n) m) :
    ∃ H : Finset R,∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l),(∀ a∈H,φ a=0 ↔ ψ a=0) →
      ((∃ x : Vec k n,((∀ i,eval₂ φ x (G i)=0) ∧ eval₂ φ x u≠0) ∧
        ¬∃ y : Vec k m,(∀ j,eval₂ (eval₂Hom φ x) y (W j)=0) ∧ eval₂ (eval₂Hom φ x) y v≠0) ↔
       (∃ x : Vec l n,((∀ i,eval₂ ψ x (G i)=0) ∧ eval₂ ψ x u≠0) ∧
        ¬∃ y : Vec l m,(∀ j,eval₂ (eval₂Hom ψ x) y (W j)=0) ∧ eval₂ (eval₂Hom ψ x) y v≠0)) := by
  classical
  let A := Poly R n
  let U : PrimeSpectrum.BasicConstructibleSetData A := ⟨u,s,G⟩
  let T₀ : PrimeSpectrum.ConstructibleSetData A := {U}
  obtain ⟨T,counter⟩ := chart_elimination_over_parameters v W
  obtain ⟨V,description⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr
    (T₀.isConstructible_toSet.sdiff T.isConstructible_toSet)
  choose H tests using fun Z : ↥V ↦ chartSolubility_tests Z.val.f Z.val.g
  have split {k : Type} [Field k] [IsAlgClosed k] (φ : R →+* k) :
      (∃ x : Vec k n,((∀ i,eval₂ φ x (G i)=0) ∧ eval₂ φ x u≠0) ∧
        ¬∃ y : Vec k m,(∀ j,eval₂ (eval₂Hom φ x) y (W j)=0) ∧ eval₂ (eval₂Hom φ x) y v≠0) ↔
      ∃ Z : ↥V,∃ x : Vec k n,(∀ i,eval₂ φ x (Z.val.g i)=0) ∧ eval₂ φ x Z.val.f≠0 := by
    have per (x : Vec k n) :
        (((∀ i,eval₂ φ x (G i)=0) ∧ eval₂ φ x u≠0) ∧
          ¬∃ y : Vec k m,(∀ j,eval₂ (eval₂Hom φ x) y (W j)=0) ∧ eval₂ (eval₂Hom φ x) y v≠0) ↔
        ∃ Z : ↥V,(∀ i,eval₂ φ x (Z.val.g i)=0) ∧ eval₂ φ x Z.val.f≠0 := by
      let ev := eval₂Hom φ x
      let p : PrimeSpectrum A := ⟨RingHom.ker ev,RingHom.ker_isPrime _⟩
      have first : p∈T₀.toSet ↔ (∀ i,eval₂ φ x (G i)=0) ∧ eval₂ φ x u≠0 := by
        rw [spectrumChartPoint ev]
        simp only [T₀,Finset.mem_singleton,exists_eq_left]
        rfl
      rw [←first,counter k ev,←spectrumChartPoint ev]
      change p∈T₀.toSet \ T.toSet ↔ _
      rw [←description,spectrumChartPoint ev]
      exact ⟨fun ⟨Z,h,values⟩ ↦ ⟨⟨Z,h⟩,values⟩,fun ⟨Z,values⟩ ↦ ⟨Z.val,Z.property,values⟩⟩
    exact ⟨fun ⟨x,hx⟩ ↦ let ⟨Z,hZ⟩ := (per x).mp hx; ⟨Z,x,hZ⟩,
      fun ⟨Z,x,hx⟩ ↦ ⟨x,(per x).mpr ⟨Z,hx⟩⟩⟩
  refine ⟨Finset.univ.biUnion H,?_⟩
  intro k l _ _ _ _ φ ψ same
  rw [split,split]
  exact exists_congr fun Z ↦ tests Z k l φ ψ (fun a ha ↦ same a (Finset.mem_biUnion.mpr ⟨Z,Finset.mem_univ _,ha⟩))

end DimensionGrowth
