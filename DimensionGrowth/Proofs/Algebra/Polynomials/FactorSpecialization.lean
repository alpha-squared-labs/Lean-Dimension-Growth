/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ChartProjection
public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.LocalJets
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Finite tests for an affine equation to retain geometric irreducibility
and its exact degree. The parameter ring is fixed before the characteristic. -/

public noncomputable section
open MvPolynomial
open scoped Classical BigOperators
namespace DimensionGrowth

abbrev AffineTerms (n e : ℕ) := ↥(jetExponents n (e+1))

/-- A polynomial of total degree at most e in its original monomial basis. -/
@[expose] def affineFromCoefficients {R : Type*} [CommRing R] {n e : ℕ}
    (a : AffineTerms n e → R) : Poly R n := ∑ i, monomial i.val (a i)

private theorem term_mem {R : Type*} [CommRing R] {n e : ℕ} {F : Poly R n}
    (dF : F.totalDegree ≤ e) {d} (h : d ∈ F.support) : d ∈ jetExponents n (e+1) :=
  mem_jetExponents.mpr (Nat.lt_succ_of_le ((le_totalDegree h).trans dF))

theorem affineFromCoefficients_recover {R : Type*} [CommRing R] {n e : ℕ} (F : Poly R n)
    (dF : F.totalDegree ≤ e) : affineFromCoefficients (fun i : AffineTerms n e ↦ F.coeff i.val) = F := by
  rw [affineFromCoefficients,Finset.sum_coe_sort _ (fun d ↦ monomial d (F.coeff d))]
  exact (Finset.sum_subset (fun _ h ↦ term_mem dF h) (fun d _ hd ↦ by rw [notMem_support_iff.mp hd,map_zero])).symm.trans
    (support_sum_monomial_coeff _)

theorem coeff_affineFromCoefficients {R : Type*} [CommRing R] {n e : ℕ}
    (a : AffineTerms n e → R) (i : AffineTerms n e) : (affineFromCoefficients a).coeff i.val = a i := by
  simp only [affineFromCoefficients,coeff_sum,coeff_monomial,Subtype.val_inj]
  simp

theorem degree_affineFromCoefficients {R : Type*} [CommRing R] {n e : ℕ}
    (a : AffineTerms n e → R) : (affineFromCoefficients a).totalDegree ≤ e := by
  exact totalDegree_finsetSum_le (fun i _ ↦ (totalDegree_monomial_le i.val (a i)).trans
    (Nat.le_of_lt_succ (mem_jetExponents.mp i.property)))

theorem map_affineFromCoefficients {R S : Type*} [CommRing R] [CommRing S] {n e : ℕ}
    (φ : R →+* S) (a : AffineTerms n e → R) :
    MvPolynomial.map φ (affineFromCoefficients a) = affineFromCoefficients (φ ∘ a) := by
  simp [affineFromCoefficients,map_monomial]

/-- Choose one nonconstant coefficient on each candidate factor. Equality
of their product with the given equation is tested on the finite support
of a universal difference, before specializing to either field. -/
private theorem factorChart_tests {R : Type} [CommRing R] {n : ℕ} (P : Poly R n) (e : ℕ)
    (i j : AffineTerms n e) :
    ∃ T : PrimeSpectrum.ConstructibleSetData R,
      ∀ (k : Type) [Field k] [IsAlgClosed k] (φ : R →+* k),
      (∃ f g : Poly k n, f.totalDegree ≤ e ∧ g.totalDegree ≤ e ∧
        MvPolynomial.map φ P = f*g ∧ f.coeff i.val ≠ 0 ∧ g.coeff j.val ≠ 0) ↔
      ∃ U ∈ T, (∀ s, φ (U.g s) = 0) ∧ φ U.f ≠ 0 := by
  let D := AffineTerms n e
  let ord := Fintype.equivFin (Bool × D)
  let m := Fintype.card (Bool × D)
  let F (b : Bool) := affineFromCoefficients (fun i : D ↦ (X (ord (b,i)) : Poly R m))
  let Q := MvPolynomial.map (C : R →+* Poly R m) P - F false * F true
  let inds := Fintype.equivFin Q.support
  let eqs := fun s ↦ Q.coeff (inds.symm s).val
  let unitTest : Poly R m := X (ord (false,i))*X (ord (true,j))
  obtain ⟨T,test⟩ := chart_elimination_over_parameters unitTest eqs
  refine ⟨T,?_⟩
  intro k _ _ φ
  rw [← test k φ]
  let part (x : Vec k m) (b : Bool) := affineFromCoefficients (fun z : D ↦ x (ord (b,z)))
  have form (x : Vec k m) (b) : MvPolynomial.map (eval₂Hom φ x) (F b) = part x b := by
    dsimp only [F]
    rw [map_affineFromCoefficients]
    exact congrArg (affineFromCoefficients (n := n) (e := e)) (funext fun z ↦ eval₂Hom_X' φ x _)
  have coeffs (x : Vec k m) : (∀ s, eval₂ φ x (eqs s) = 0) ↔
      MvPolynomial.map (eval₂Hom φ x) Q = 0 := by
    constructor
    · intro h
      ext d
      rw [coeff_map]
      change _ = 0
      by_cases hd : d ∈ Q.support
      · simpa only [eqs,Equiv.symm_apply_apply,coe_eval₂Hom] using h (inds ⟨d,hd⟩)
      · rw [notMem_support_iff.mp hd,map_zero]
    · intro h s
      simpa [eqs,coeff_map] using congrArg (fun p : Poly k n ↦ p.coeff (inds.symm s).val) h
  have split (x : Vec k m) : (∀ s, eval₂ φ x (eqs s) = 0) ↔ MvPolynomial.map φ P = part x false * part x true := by
    rw [coeffs]
    simp [Q,map_map,form,sub_eq_zero]
  have unit (x : Vec k m) : eval₂ φ x unitTest ≠ 0 ↔ x (ord (false,i)) ≠ 0 ∧ x (ord (true,j)) ≠ 0 := by
    change eval₂Hom φ x (X _ * X _) ≠ 0 ↔ _
    simp
  constructor
  · rintro ⟨f,g,hf,hg,eq,fi,gj⟩
    let x : Vec k m := fun z ↦ if (ord.symm z).1 then g.coeff (ord.symm z).2.val else f.coeff (ord.symm z).2.val
    have one : part x false = f := by simpa [part,x] using affineFromCoefficients_recover f hf
    have two : part x true = g := by simpa [part,x] using affineFromCoefficients_recover g hg
    exact ⟨x,(split x).mpr (by rwa [one,two]),(unit x).mpr (by simpa [x] using And.intro fi gj)⟩
  · rintro ⟨x,h,openTest⟩
    obtain ⟨fi,gj⟩ := (unit x).mp openTest
    exact ⟨part x false,part x true,degree_affineFromCoefficients _,degree_affineFromCoefficients _,
      (split x).mp h,by simpa only [part,coeff_affineFromCoefficients] using fi,
      by simpa only [part,coeff_affineFromCoefficients] using gj⟩

private theorem nonconstant_term {k : Type} [Field k] {n e : ℕ} {f : Poly k n}
    (d : f.totalDegree ≤ e) (nf : f ≠ 0) (nu : ¬IsUnit f) :
    ∃ i : AffineTerms n e, i.val ≠ 0 ∧ f.coeff i.val ≠ 0 := by
  by_contra! h
  have eq : f = C (f.coeff 0) := by
    ext i
    by_cases hz : i = 0
    · simp [hz]
    simp only [coeff_C,Ne.symm hz,ite_false]
    by_contra ne
    exact ne (h ⟨i,term_mem d (mem_support_iff.mpr ne)⟩ hz)
  have nz : f.coeff 0 ≠ 0 := fun h ↦ nf (eq.trans (by simp [h]))
  exact nu (eq ▸ (isUnit_iff_ne_zero.mpr nz).map C)

/-- A fixed finite list of coefficient-ring elements detects absolute
irreducibility and degree in two algebraically closed specializations.
This uniform test works for affine polynomials in arbitrary characteristic. -/
theorem affineIrreducibility_tests {R : Type} [CommRing R] {n : ℕ} (P : Poly R n) (e : ℕ) (he : 1 ≤ e) :
    ∃ H : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
    (φ : R →+* k) (ψ : R →+* l), (∀ f ∈ H, φ f = 0 ↔ ψ f = 0) →
    (MvPolynomial.map φ P).totalDegree = e → Irreducible (MvPolynomial.map φ P) →
      (MvPolynomial.map ψ P).totalDegree = e ∧ Irreducible (MvPolynomial.map ψ P) := by
  let D := AffineTerms n e
  choose T test using factorChart_tests P e
  let tests (U : PrimeSpectrum.BasicConstructibleSetData R) := insert U.f (Finset.univ.image U.g)
  let pair (ij : D × D) := (T ij.1 ij.2).biUnion tests
  let C := P.support.image (fun i ↦ P.coeff i)
  refine ⟨C ∪ Finset.univ.biUnion pair,?_⟩
  intro k l _ _ _ _ φ ψ agree dφ irr
  have same : (MvPolynomial.map φ P).support = (MvPolynomial.map ψ P).support := by
    ext d
    simp only [mem_support_iff,coeff_map]
    by_cases h : d ∈ P.support
    · exact not_congr (agree _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)))
    · simp [notMem_support_iff.mp h]
  have dψ : (MvPolynomial.map ψ P).totalDegree = e := by simpa only [totalDegree,same] using dφ
  refine ⟨dψ,⟨fun u ↦ by have := (isUnit_iff_totalDegree_of_isReduced.mp u).2; omega,?_⟩⟩
  intro f g eq
  by_contra! h
  have nz : MvPolynomial.map ψ P ≠ 0 := fun z ↦ by rw [z,totalDegree_zero] at dψ; omega
  have nf : f ≠ 0 := fun z ↦ nz (by simp [eq,z])
  have ng : g ≠ 0 := fun z ↦ nz (by simp [eq,z])
  have degs : f.totalDegree+g.totalDegree = e := by rwa [eq,totalDegree_mul_of_isDomain nf ng] at dψ
  obtain ⟨i,ni,fi⟩ := nonconstant_term (by omega : f.totalDegree ≤ e) nf h.1
  obtain ⟨j,nj,gj⟩ := nonconstant_term (by omega : g.totalDegree ≤ e) ng h.2
  obtain ⟨U,hU,zero,unit⟩ := (test i j l ψ).mp ⟨f,g,by omega,by omega,eq,fi,gj⟩
  have incl (a) (ha : a ∈ tests U) := agree a (Finset.mem_union_right C
    (Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨U,hU,ha⟩⟩))
  obtain ⟨f',g',_,_,fac,fi',gj'⟩ := (test i j k φ).mpr ⟨U,hU,
    fun s ↦ (incl _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ s)))).mpr (zero s),
    fun z ↦ unit ((incl _ (Finset.mem_insert_self ..)).mp z)⟩
  rcases irr.isUnit_or_isUnit fac with u | u
  · obtain ⟨z,_,hz⟩ := isUnit_iff_eq_C_of_isReduced.mp u
    exact fi' (by simp [hz,coeff_C,Ne.symm ni])
  · obtain ⟨z,_,hz⟩ := isUnit_iff_eq_C_of_isReduced.mp u
    exact gj' (by simp [hz,coeff_C,Ne.symm nj])

end DimensionGrowth
