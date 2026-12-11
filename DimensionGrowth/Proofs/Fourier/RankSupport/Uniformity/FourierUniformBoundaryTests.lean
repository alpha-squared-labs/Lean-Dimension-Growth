/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseBoundaryStratification
import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
import Mathlib.Topology.Spectral.ConstructibleTopology
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Uniform separation of the polynomial tests for a constructible
stratification on the phase line, over all components and fields. -/
@[expose] public noncomputable section
open Polynomial PrimeSpectrum Topology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem rootSeparationCharts {R : Type} [CommRing R] (g f : Polynomial R)
    (P : PrimeSpectrum R) : ∃ r : R, r ∉ P.asIdeal ∧ (g.map (Ideal.Quotient.mk P.asIdeal) ≠ 0 →
      phaseRootSeparation (g.map (Ideal.Quotient.mk P.asIdeal)) (f.map (Ideal.Quotient.mk P.asIdeal))
        (Ideal.Quotient.mk P.asIdeal r)) := by
  by_cases nz : g.map (Ideal.Quotient.mk P.asIdeal) ≠ 0
  · obtain ⟨c,cn,good⟩ := phaseRootSeparation_onOpen _ (f.map (Ideal.Quotient.mk P.asIdeal)) nz
    obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨r,fun bad ↦ cn (hr.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr bad)),fun _ ↦ hr ▸ good⟩
  · exact ⟨1,P.isPrime.one_notMem,fun h ↦ (nz h).elim⟩

/-- Finitely many denominators on the integral coefficient model suffice
for every domain-valued specialization. -/
theorem phaseRootSeparation_finiteTests {R : Type} [CommRing R] [IsNoetherianRing R]
    (g f : Polynomial R) :
    ∃ tests : Finset R, ∀ (S : Type) [CommRing S] [IsDomain S] (φ : R →+* S),
      g.map φ ≠ 0 → ∃ c ∈ tests, φ c ≠ 0 ∧ phaseRootSeparation (g.map φ) (f.map φ) (φ c) := by
  classical
  choose r good charts using rootSeparationCharts g f
  let V (P : PrimeSpectrum R) := zeroLocus (P.asIdeal : Set R) ∩ (basicOpen (r P) : Set (PrimeSpectrum R))
  have hc (P : PrimeSpectrum R) : IsConstructible (V P) := by
    apply IsConstructible.inter _ isConstructible_basicOpen
    obtain ⟨t,eq⟩ := IsNoetherian.noetherian P.asIdeal
    rw [←eq,zeroLocus_span,←isConstructible_compl]
    exact (isRetrocompact_zeroLocus_compl t.finite_toSet).isConstructible (isClosed_zeroLocus _).isOpen_compl
  let O (P : PrimeSpectrum R) : Set (WithConstructibleTopology (PrimeSpectrum R)) := WithTopology.ofTopology ⁻¹' V P
  have op (P : PrimeSpectrum R) : IsOpen (O P) := by
    apply WithConstructibleTopology.isOpen_iff.mpr
    change @IsOpen _ (constructibleTopology (PrimeSpectrum R)) (V P)
    rw [constructibleTopology_eq_generateFrom_isConstructible]
    exact TopologicalSpace.isOpen_generateFrom_of_mem (hc P)
  obtain ⟨t,cover⟩ := isCompact_univ.elim_finite_subcover O op (fun x _ ↦
    Set.mem_iUnion.mpr ⟨WithTopology.ofTopology x,(fun _ hz ↦ hz),good _⟩)
  refine ⟨t.image r,fun S _ _ φ nz ↦ ?_⟩
  let η : PrimeSpectrum S := ⟨⊥,Ideal.isPrime_bot⟩
  let x := comap φ η
  obtain ⟨P,mem,inside⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_univ
    (WithTopology.toTopology (constructibleTopology (PrimeSpectrum R)) x)))
  change (↑P.asIdeal : Set R) ⊆ x.asIdeal ∧ r P ∉ x.asIdeal at inside
  let ψ := Ideal.Quotient.lift P.asIdeal φ (fun a ha ↦ Ideal.mem_bot.mp (inside.1 ha))
  have comp : ψ.comp (Ideal.Quotient.mk P.asIdeal) = φ := RingHom.ext fun _ ↦ rfl
  have lift (v : Polynomial R) : (v.map (Ideal.Quotient.mk P.asIdeal)).map ψ = v.map φ := by rw [Polynomial.map_map,comp]
  have ok := charts P (fun bad ↦ nz ((lift g).symm.trans (by rw [bad,Polynomial.map_zero])))
  refine ⟨r P,Finset.mem_image_of_mem _ mem,fun zero ↦ inside.2 (Ideal.mem_bot.mpr zero),?_⟩
  have val : ψ (Ideal.Quotient.mk P.asIdeal (r P)) = φ (r P) := DFunLike.congr_fun comp _
  simpa only [lift,val] using phaseRootSeparation_map ok ψ

open MvPolynomial
private theorem lastPhaseCoefficients_bounded {m p : ℕ} {K : Type} [Field K]
    (a : Poly K (p+1)) (cap : a.totalDegree ≤ m) :
    (lastPhasePolynomial a).natDegree ≤ m ∧ ∀ i : ℕ, ((lastPhasePolynomial a).coeff i).totalDegree ≤ m := by
  let v := rename (finRotate (p+1)) a
  let F := lastPhasePolynomial a
  have fv : (finSuccEquiv K p) v = F := rfl
  have vd := (totalDegree_rename_le (finRotate (p+1)) a).trans cap
  refine ⟨?_,fun i ↦ ?_⟩
  · change F.natDegree ≤ m
    rw [←fv,natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree v 0).trans vd
  · by_cases zero : F.coeff i = 0
    · change (F.coeff i).totalDegree ≤ m
      rw [zero,totalDegree_zero]
      omega
    · exact (Nat.le_add_right ..).trans ((totalDegree_coeff_finSuccEquiv_add_le v i (fv ▸ zero)).trans vd)

/-- The parameter polynomial has bounded degree independently of the field,
the parameter prime and the ambient dimension. The identity works in the
original component ring and therefore on its entire root scheme. -/
theorem phaseRootSeparation_uniformCut (m : ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (p : ℕ) (Q : PrimeSpectrum (Poly K p)) (g f : Poly K (p+1)),
      g.totalDegree ≤ m → f.totalDegree ≤ m → g ∉ (phaseCylinderPrime Q).asIdeal →
      ∃ h : Poly K p,h ∉ Q.asIdeal ∧ h.totalDegree ≤ N ∧
        phaseRootSeparation (componentPhaseBoundaryPolynomial Q g) (componentPhaseBoundaryPolynomial Q f)
          (Ideal.Quotient.mk Q.asIdeal h) := by
  let Idx := Sum (Fin (m+1)) (Fin (m+1))
  let R := MvPolynomial Idx ℤ
  let U (a : Fin (m+1) → Idx) : Polynomial R := Polynomial.ofFn (m+1) (fun i ↦ MvPolynomial.X (a i))
  obtain ⟨tests,on⟩ := phaseRootSeparation_finiteTests (U Sum.inl) (U Sum.inr)
  refine ⟨tests.sup (fun r ↦ r.totalDegree*m),fun K _ p Q g f dg df live ↦ ?_⟩
  let π := Ideal.Quotient.mk Q.asIdeal
  let z : Idx → Poly K p := Sum.elim (fun i ↦ (lastPhasePolynomial g).coeff i) (fun i ↦ (lastPhasePolynomial f).coeff i)
  let φ := MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom K)) z
  have cap (i : Idx) : (z i).totalDegree ≤ m := by
    cases i with
    | inl i => exact (lastPhaseCoefficients_bounded g dg).2 i
    | inr i => exact (lastPhaseCoefficients_bounded f df).2 i
  have spec (a : Fin (m+1) → Idx) (w : Poly K (p+1)) (dw : w.totalDegree ≤ m)
      (same : ∀ i,z (a i) = (lastPhasePolynomial w).coeff i) :
      (U a).map (π.comp φ) = componentPhaseBoundaryPolynomial Q w := by
    rw [←Polynomial.map_map]
    apply congrArg (Polynomial.map π)
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    rw [Polynomial.coeff_map]
    by_cases hi : i < m+1
    · rw [ofFn_coeff_eq_val_of_lt _ hi]
      exact (MvPolynomial.eval₂Hom_X' (MvPolynomial.C.comp (Int.castRingHom K)) z _).trans (same ⟨i,hi⟩)
    · rw [ofFn_coeff_eq_zero_of_ge _ (by omega),map_zero,Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (lastPhaseCoefficients_bounded w dw).1 (by omega))]
  have eg := spec Sum.inl g dg (fun _ ↦ rfl)
  have ef := spec Sum.inr f df (fun _ ↦ rfl)
  obtain ⟨r,mem,rn,ready⟩ := on _ (π.comp φ) (fun bad ↦ live (Ideal.mem_bot.mpr (eg.symm.trans bad)))
  refine ⟨φ r,fun bad ↦ rn (Ideal.Quotient.eq_zero_iff_mem.mpr bad),
    (MvPolynomial.totalDegree_eval₂_C_comp_le r (Int.castRingHom K) (fun i _ ↦ cap i)).trans
      (Finset.le_sup (f:=fun r : R ↦ r.totalDegree*m) mem),?_⟩
  rwa [eg,ef] at ready

end DimensionGrowth.Fourier
