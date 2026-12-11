/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierReducedPhaseBoundary
import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierEtalePresentationCut
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
import Mathlib.Topology.Spectral.ConstructibleTopology

/-! A finite list of principal cuts spreads the reduced root scheme of a
fixed phase equation in every sufficiently large residue characteristic. -/
@[expose] public noncomputable section
open Polynomial PrimeSpectrum Topology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Both divisibilities remain valid after arbitrary base change. -/
def hasReducedPhaseBoundary {R : Type} [CommRing R] (g : Polynomial R) (c : R) : Prop :=
  ∃ q : Polynomial (Localization.Away c), q.Monic ∧ q.Separable ∧ q ∣ g.map (algebraMap R _) ∧
    ∃ n : ℕ, g.map (algebraMap R _) ∣ q^n

theorem hasReducedPhaseBoundary_map {R S : Type} [CommRing R] [CommRing S]
    (g : Polynomial R) (c : R) (h : hasReducedPhaseBoundary g c) (φ : R →+* S) :
    hasReducedPhaseBoundary (g.map φ) (φ c) := by
  obtain ⟨q,mon,sep,div,n,pow⟩ := h
  let ψ := (algebraMap S (Localization.Away (φ c))).comp φ
  have unit : IsUnit (ψ c) := IsLocalization.Away.algebraMap_isUnit (S:=Localization.Away (φ c)) (φ c)
  let f : Localization.Away c →+* Localization.Away (φ c) := IsLocalization.Away.lift c unit
  have agree : f.comp (algebraMap R _) = (algebraMap S _).comp φ := IsLocalization.Away.lift_comp ..
  have base : (g.map (algebraMap R _)).map f = (g.map φ).map (algebraMap S _) := by
    rw [Polynomial.map_map,agree,Polynomial.map_map]
  refine ⟨q.map f,mon.map f,sep.map,base ▸ Polynomial.map_dvd f div,n,?_⟩
  simpa only [base,Polynomial.map_pow] using Polynomial.map_dvd f pow

private theorem reducedPhaseCharts {R : Type} [CommRing R] (f : Polynomial R) (m : ℕ)
    (degree : f.natDegree ≤ m) (P : PrimeSpectrum R) :
    ∃ r : R, r ∉ P.asIdeal ∧
      ((f.map (Ideal.Quotient.mk P.asIdeal)) ≠ 0 → (m.factorial : R ⧸ P.asIdeal) ≠ 0 →
        hasReducedPhaseBoundary (f.map (Ideal.Quotient.mk P.asIdeal)) (Ideal.Quotient.mk P.asIdeal r)) := by
  let G := f.map (Ideal.Quotient.mk P.asIdeal)
  by_cases nz : G ≠ 0
  · by_cases fact : (m.factorial : R ⧸ P.asIdeal) ≠ 0
    · have cap := (natDegree_map_le (f:=Ideal.Quotient.mk P.asIdeal) (p:=f)).trans degree
      obtain ⟨k,eq⟩ := Nat.factorial_dvd_factorial cap
      have good : (G.natDegree.factorial : R ⧸ P.asIdeal) ≠ 0 := by
        intro bad
        apply fact
        change m.factorial = G.natDegree.factorial*k at eq
        rw [eq,Nat.cast_mul,bad,zero_mul]
      obtain ⟨c,cn,q,mon,sep,_,div,pow,_⟩ := phaseBoundary_reducedEtaleOnOpen G nz good
      obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective c
      exact ⟨r,fun mem ↦ cn (hr.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr mem)),
        fun _ _ ↦ hr ▸ (show hasReducedPhaseBoundary G c from ⟨q,mon,sep,div,pow⟩)⟩
    · exact ⟨1,P.isPrime.one_notMem,fun _ h ↦ (fact h).elim⟩
  · exact ⟨1,P.isPrime.one_notMem,fun h _ ↦ (nz h).elim⟩

/-- The exceptional test is chosen from a finite list fixed on the integral
coefficient space, before choosing the specialized domain or its prime. -/
theorem reducedPhaseBoundary_finiteTests {R : Type} [CommRing R] [IsNoetherianRing R]
    (f : Polynomial R) (m : ℕ) (degree : f.natDegree ≤ m) :
    ∃ tests : Finset R, ∀ (S : Type) [CommRing S] [IsDomain S] (φ : R →+* S),
      f.map φ ≠ 0 → (m.factorial : S) ≠ 0 → ∃ c ∈ tests, φ c ≠ 0 ∧ hasReducedPhaseBoundary (f.map φ) (φ c) := by
  classical
  choose r good charts using reducedPhaseCharts f m degree
  let V (P : PrimeSpectrum R) := PrimeSpectrum.zeroLocus (P.asIdeal : Set R) ∩ (basicOpen (r P) : Set (PrimeSpectrum R))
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
  refine ⟨t.image r,fun S _ _ φ nz fact ↦ ?_⟩
  let η : PrimeSpectrum S := ⟨⊥,Ideal.isPrime_bot⟩
  let x := comap φ η
  obtain ⟨P,mem,inside⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_univ
    (WithTopology.toTopology (constructibleTopology (PrimeSpectrum R)) x)))
  change (↑P.asIdeal : Set R) ⊆ x.asIdeal ∧ r P ∉ x.asIdeal at inside
  let ψ := Ideal.Quotient.lift P.asIdeal φ (fun a ha ↦ Ideal.mem_bot.mp (inside.1 ha))
  have comp : ψ.comp (Ideal.Quotient.mk P.asIdeal) = φ := RingHom.ext fun _ ↦ rfl
  have lift : (f.map (Ideal.Quotient.mk P.asIdeal)).map ψ = f.map φ := by rw [Polynomial.map_map,comp]
  have ok := charts P (fun bad ↦ nz (lift.symm.trans (by rw [bad,Polynomial.map_zero])))
    (fun bad ↦ fact (by simpa only [map_natCast,map_zero] using congrArg ψ bad))
  refine ⟨r P,Finset.mem_image_of_mem _ mem,fun zero ↦ inside.2 (Ideal.mem_bot.mpr zero),?_⟩
  have transported := hasReducedPhaseBoundary_map _ _ ok ψ
  rwa [lift] at transported

open MvPolynomial

/-- A possibly repeated residual phase equation of total degree at most m
has finite étale reduced support on a dense original parameter open of
degree bounded in m alone. The ambient dimension and prime ideal vary. -/
theorem phaseBoundary_uniformReducedEtaleCut (m : ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (p : ℕ) (Q : PrimeSpectrum (Poly K p)) (d : Poly K (p+1)),
      d.totalDegree ≤ m → d ∉ (phaseCylinderPrime Q).asIdeal → (m.factorial : K) ≠ 0 →
      ∃ h : Poly K p, h ∉ Q.asIdeal ∧ h.totalDegree ≤ N ∧
        complexity {z | MvPolynomial.eval z h ≠ 0} (p+(N+1)+1) ∧
        hasReducedPhaseBoundary (componentPhaseBoundaryPolynomial Q d) (Ideal.Quotient.mk Q.asIdeal h) := by
  let R := Poly ℤ (m+1)
  let U : Polynomial R := Polynomial.ofFn (m+1) MvPolynomial.X
  have um : U.natDegree ≤ m := Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega : 1 ≤ m+1) _)
  obtain ⟨tests,on⟩ := reducedPhaseBoundary_finiteTests U m um
  refine ⟨tests.sup (fun r ↦ r.totalDegree*m),fun K _ p Q d degree live fact ↦ ?_⟩
  let π := Ideal.Quotient.mk Q.asIdeal
  let v := rename (finRotate (p+1)) d
  let F := lastPhasePolynomial d
  have fv : (finSuccEquiv K p) v = F := rfl
  have vd := (totalDegree_rename_le (finRotate (p+1)) d).trans degree
  have fd : F.natDegree ≤ m := by
    rw [←fv,natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree v 0).trans vd
  let z (i : Fin (m+1)) := F.coeff i
  have cap (i : Fin (m+1)) : (z i).totalDegree ≤ m := by
    by_cases zero : F.coeff i = 0
    · change (F.coeff i).totalDegree ≤ m
      rw [zero,totalDegree_zero]
      omega
    · have h := (totalDegree_coeff_finSuccEquiv_add_le v i (fv ▸ zero)).trans vd
      exact (Nat.le_add_right ..).trans h
  let φ := MvPolynomial.eval₂Hom (MvPolynomial.C.comp (Int.castRingHom K)) z
  have eq : U.map φ = F := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    rw [Polynomial.coeff_map]
    by_cases hi : i < m+1
    · rw [ofFn_coeff_eq_val_of_lt _ hi]
      exact MvPolynomial.eval₂Hom_X' (MvPolynomial.C.comp (Int.castRingHom K)) z ⟨i,hi⟩
    · rw [ofFn_coeff_eq_zero_of_ge _ (by omega),map_zero,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have comp : U.map (π.comp φ) = componentPhaseBoundaryPolynomial Q d := by rw [←Polynomial.map_map,eq]
  have nz : U.map (π.comp φ) ≠ 0 := fun bad ↦ live (Ideal.mem_bot.mpr (comp.symm.trans bad))
  let ι := algebraMap K (Poly K p ⧸ Q.asIdeal)
  have fact' : (m.factorial : Poly K p ⧸ Q.asIdeal) ≠ 0 := by rw [←map_natCast ι]; simpa only [map_zero] using ι.injective.ne fact
  obtain ⟨r,mem,rn,ready⟩ := on _ (π.comp φ) nz fact'
  have hd := (MvPolynomial.totalDegree_eval₂_C_comp_le r (Int.castRingHom K) (fun i _ ↦ cap i)).trans
    (Finset.le_sup (f:=fun r : R ↦ r.totalDegree*m) mem)
  refine ⟨φ r,fun bad ↦ rn (Ideal.Quotient.eq_zero_iff_mem.mpr bad),hd,principalCut_complexity _ hd,?_⟩
  rwa [comp] at ready

/-- The reduced equation has a finite étale root algebra of rank at most
the original phase degree, and defines exactly the same roots over every
geometric field of the chosen parameter open. -/
theorem hasReducedPhaseBoundary_geometricRoots {R : Type} [CommRing R] [IsDomain R]
    (g : Polynomial R) (nz : g ≠ 0) (c : R) (cn : c ≠ 0) (good : hasReducedPhaseBoundary g c) :
    let S := Localization.Away c
    let G := g.map (algebraMap R S)
    ∃ q : Polynomial S, q.Monic ∧ q.natDegree ≤ g.natDegree ∧
      Module.Finite S (AdjoinRoot q) ∧ Algebra.Etale S (AdjoinRoot q) ∧
      Nonempty (Module.Basis (Fin q.natDegree) S (AdjoinRoot q)) ∧
      ∀ (L : Type) [Field L] (ρ : S →+* L) (x : L), (G.map ρ).eval x = 0 ↔ (q.map ρ).eval x = 0 := by
  let S := Localization.Away c
  let η := algebraMap R S
  let : IsDomain S := Localization.Away.isDomain cn
  have inj := IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors cn)
  obtain ⟨q,mon,sep,div,n,pow⟩ := good
  have gn := (Polynomial.map_ne_zero_iff inj).mpr nz
  refine ⟨q,mon,(Polynomial.natDegree_le_of_dvd div gn).trans_eq (natDegree_map_eq_of_injective inj g),
    mon.finite_adjoinRoot,mon.etale_adjoinRoot_iff.mpr sep,⟨AdjoinRoot.powerBasisAux' mon⟩,fun L _ ρ x ↦ ?_⟩
  let ev := (Polynomial.evalRingHom x).comp (Polynomial.mapRingHom ρ)
  change ev (g.map η) = 0 ↔ ev q = 0
  refine ⟨fun h ↦ ?_,fun h ↦ ?_⟩
  · have z := _root_.map_dvd ev pow
    rw [h,map_pow,zero_dvd_iff] at z
    exact eq_zero_of_pow_eq_zero z
  · simpa only [h,zero_dvd_iff] using _root_.map_dvd ev div

/-- For all bounded signed phases the complement of the common lissity
locus in the phase line has finite étale reduced support on a uniformly
bounded dense cut in each original parameter component in large
characteristic. The full equation may have repeated factors. -/
theorem boundedPhase_uniformResidualReducedBoundary (b : ℕ) :
    ∃ M N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n),
      A.bounded b → M < ringChar k →
      ∃ (s : IntegralPatternFormat (signedGraphFormatBudget b)) (θ : IntegralPatternRing (p+n+2) _ s →+* Alg k),
        (∀ y : Vec (Alg k) (p+n+2), y ∈ jointSignedGraph A ↔
          ∃! a : {a // a ∈ s.2}, y ∈ principalEquationPoints (integralSignedCellIdeal s (p+n+2) a.val)
            (integralSignedCellDenominator s (p+n+2) a.val (integralSignedGraphWeightIndex p n)) θ) ∧
        ∀ Q : PrimeSpectrum (Poly (Alg k) p), ∃ (h : Poly (Alg k) p) (d : Poly (Alg k) (p+1)),
          h ∉ Q.asIdeal ∧ h.totalDegree ≤ N ∧ complexity {z | MvPolynomial.eval z h ≠ 0} (p+(N+1)+1) ∧
          d ∉ (phaseCylinderPrime Q).asIdeal ∧ d.totalDegree ≤ M ∧
          hasReducedPhaseBoundary (componentPhaseBoundaryPolynomial Q d) (Ideal.Quotient.mk Q.asIdeal h) ∧
          ∀ a ∈ s.2,∀ (Λ : Type) [CommRing Λ] [Finite Λ], (ZMod 2 →+* Λ) →
            integralPhaseProjectionSignedLisseOn p n s a Λ θ (phaseCylinderPrime Q) d := by
  obtain ⟨m,families⟩ := boundedPhase_uniformResidualPhaseProjectionCut b
  obtain ⟨N,cuts⟩ := phaseBoundary_uniformReducedEtaleCut m
  refine ⟨max m 2,N,fun k _ _ p n A size large ↦ ?_⟩
  have odd : ringChar k ≠ 2 := by omega
  have fact : (m.factorial : k) ≠ 0 := by
    rw [Ne,ringChar.spec]
    exact (CharP.char_is_prime k (ringChar k)).dvd_factorial.not.mpr (by omega)
  have good : (m.factorial : Alg k) ≠ 0 := by
    rw [←map_natCast (algebraMap k (Alg k))]
    simpa only [map_zero] using (algebraMap k (Alg k)).injective.ne fact
  obtain ⟨s,θ,parts,on⟩ := families k p n A size odd
  refine ⟨s,θ,parts,fun Q ↦ ?_⟩
  obtain ⟨d,live,deg,_,loc⟩ := on (phaseCylinderPrime Q)
  obtain ⟨h,hn,hd,cx,reduced⟩ := cuts (Alg k) p Q d deg live good
  exact ⟨h,d,hn,hd,cx,live,deg.trans (le_max_left ..),reduced,loc⟩

end DimensionGrowth.Fourier
