/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootSmoothLocus
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilTerminalPhaseJacobian

/-! Geometric residue points of a terminal chart. Nonvanishing of its
Jacobian minors over algebraically closed fields detects the same
principal opens at arbitrary primes, including nonclosed primes. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A R : Type} [CommRing A] [CommRing R]

abbrev terminalResidueClosure (p : PrimeSpectrum A) := AlgebraicClosure p.asIdeal.ResidueField

abbrev terminalResidueMap (p : PrimeSpectrum A) : A →+* terminalResidueClosure p :=
  (algebraMap p.asIdeal.ResidueField (terminalResidueClosure p)).comp (algebraMap A p.asIdeal.ResidueField)

theorem terminalResidueMap_eq_zero (p : PrimeSpectrum A) (t : A) : terminalResidueMap p t = 0 ↔ t ∈ p.asIdeal := by
  rw [terminalResidueMap,RingHom.comp_apply,map_eq_zero,Ideal.algebraMap_residueField_eq_zero]

theorem terminalResidueMap_point (p : PrimeSpectrum A) :
    Spec.map (CommRingCat.ofHom (terminalResidueMap p)) (IsLocalRing.closedPoint (terminalResidueClosure p)) = p := by
  apply PrimeSpectrum.ext
  ext t
  let z := IsLocalRing.closedPoint (terminalResidueClosure p)
  change terminalResidueMap p t ∈ z.asIdeal ↔ _
  rw [z.asIdeal.eq_bot_of_prime,Ideal.mem_bot,terminalResidueMap_eq_zero]

/-- A family of principal tests which covers the geometric points of a
locally specified locus covers all its primes. The extra closed conditions
allow both original infinity coordinates and any set of face equations. -/
theorem terminalGeometricPrimeCover {ι : Type} (V : (Spec (.of A)).Opens) (Z : Set A) (δ : ι → A)
    (test : ∀ (K : Type) [Field K] [IsAlgClosed K] (ρ : A →+* K),
      Spec.map (CommRingCat.ofHom ρ) (IsLocalRing.closedPoint K) ∈ V →
      (∀ t ∈ Z, ρ t = 0) → ∃ j, ρ (δ j) ≠ 0)
    (p : PrimeSpectrum A) (hp : p ∈ V) (hz : Z ⊆ p.asIdeal) : ∃ j, δ j ∉ p.asIdeal := by
  obtain ⟨j,hj⟩ := test (terminalResidueClosure p) (terminalResidueMap p)
    (by rwa [terminalResidueMap_point]) (fun t ht ↦ (terminalResidueMap_eq_zero p t).2 (hz ht))
  exact ⟨j,fun h ↦ hj ((terminalResidueMap_eq_zero p _).2 h)⟩

/-- The resulting principal localizations cover the indicated open of the
quotient scheme, and their relative smoothness gives smoothness there. -/
theorem terminalQuotientSmooth_of_geometricCover [Algebra R A] {ι : Type} (I : Ideal A)
    (V : (Spec (.of (A ⧸ I))).Opens) (δ : ι → A)
    (test : ∀ (K : Type) [Field K] [IsAlgClosed K] (ρ : (A ⧸ I) →+* K),
      Spec.map (CommRingCat.ofHom ρ) (IsLocalRing.closedPoint K) ∈ V →
      ∃ j, ρ (Ideal.Quotient.mk I (δ j)) ≠ 0)
    (patches : ∀ j, Algebra.Smooth R (Localization.Away (Ideal.Quotient.mk I (δ j)))) :
    Smooth (V.ι ≫ Spec.algebraMap R (A ⧸ I)) := by
  apply finiteRootSmoothOpenOfPatches
  intro p hp
  obtain ⟨j,hj⟩ := terminalGeometricPrimeCover V ∅ (fun j ↦ Ideal.Quotient.mk I (δ j))
    (fun K _ _ ρ hv _ ↦ test K ρ hv) p hp (Set.empty_subset _)
  exact ⟨_,hj,patches j⟩

variable {σ τ : Type}

/-- The evaluation homomorphism at the residue coordinates of a prime is the
canonical map to the algebraic closure of its residue field. -/
theorem terminalPolynomialPoint {K : Type} [Field K] (ρ : MvPolynomial σ R →+* K) :
    eval₂Hom (ρ.comp C) (fun i ↦ ρ (X i)) = ρ := by
  apply MvPolynomial.ringHom_ext <;> simp

/-- Evaluate a terminal two-block polynomial after specializing both
blocks: the coefficient variables are the remaining spatial coordinates
and the outside variables are the active toric face coordinates. -/
theorem terminalNestedPoint {K : Type} [Field K] (ρ : MvPolynomial τ (MvPolynomial σ R) →+* K)
    (P : MvPolynomial τ (MvPolynomial σ R)) :
    let φ := (ρ.comp C).comp C
    let x := fun i : σ ↦ ρ (C (X i))
    let y := fun j : τ ↦ ρ (X j)
    eval₂Hom (eval x) y (map (map φ) P) = ρ P := by
  intro φ x y
  have base : (eval x).comp (map φ) = ρ.comp C := by
    apply MvPolynomial.ringHom_ext <;> simp [φ,x]
  have eq : (eval₂Hom (eval x) y).comp (map (map φ)) = ρ := by
    apply MvPolynomial.ringHom_ext
    · intro t; simp only [RingHom.comp_apply,map_C,eval₂Hom_C]
      exact DFunLike.congr_fun base t
    · intro i; simp [y]
  exact DFunLike.congr_fun eq P

/-- In particular a derivative in a toric coordinate commutes with
geometric evaluation of the entire nested terminal polynomial. -/
theorem terminalNestedToricPartial {K : Type} [Field K] (ρ : MvPolynomial τ (MvPolynomial σ R) →+* K)
    (P : MvPolynomial τ (MvPolynomial σ R)) (j : τ) :
    let φ := (ρ.comp C).comp C
    let x := fun i : σ ↦ ρ (C (X i))
    let y := fun l : τ ↦ ρ (X l)
    eval₂Hom (eval x) y (pderiv j (map (map φ) P)) = ρ (pderiv j P) := by
  intro φ x y
  rw [pderiv_map]
  exact terminalNestedPoint ρ (pderiv j P)

/-- On a terminal hypersurface over an arbitrary coefficient open, the
geometric tangent direction at double infinity yields a partial outside
the prime. Its coordinate is either invertible locally or one of the
unmarked spatial coordinates, so the same minor works on every face
through that prime. -/
theorem terminalFlatPrimeDerivative {m : ℕ} (U : (Spec (.of R)).Opens) (Z W G : Poly R (m+2))
    (pointwise : ∀ (K : Type) [Field K] [IsAlgClosed K] (φ : R →+* K) (y : Vec K (m+2)),
      Spec.map (CommRingCat.ofHom φ) (IsLocalRing.closedPoint K) ∈ U →
      eval y (map φ Z) = 0 → eval y (map φ W) = 0 → eval y (map φ G) = 0 →
      ∃ j, eval y (pderiv j (map φ G)) ≠ 0 ∧ (y j ≠ 0 ∨ ∃ l : Fin m, j = l.succ.succ))
    (p : PrimeSpectrum (Poly R (m+2))) (good : Spec.algebraMap R (Poly R (m+2)) p ∈ U)
    (z : Z ∈ p.asIdeal) (w : W ∈ p.asIdeal) (on : G ∈ p.asIdeal) :
    ∃ j, pderiv j G ∉ p.asIdeal ∧ (X j ∉ p.asIdeal ∨ ∃ l : Fin m, j = l.succ.succ) := by
  let K := terminalResidueClosure p
  let ρ := terminalResidueMap p
  let φ := ρ.comp C
  let y : Fin (m+2) → K := fun i ↦ ρ (X i)
  have value (P : Poly R (m+2)) : eval y (map φ P) = ρ P := by
    rw [MvPolynomial.eval_map]
    exact DFunLike.congr_fun (terminalPolynomialPoint ρ) P
  have param : Spec.map (CommRingCat.ofHom φ) (IsLocalRing.closedPoint K) ∈ U := by
    change Spec.algebraMap R (Poly R (m+2)) (Spec.map (CommRingCat.ofHom ρ) (IsLocalRing.closedPoint K)) ∈ U
    rwa [terminalResidueMap_point]
  have vanish (P : Poly R (m+2)) (hp : P ∈ p.asIdeal) : eval y (map φ P) = 0 := (value P).trans ((terminalResidueMap_eq_zero p P).2 hp)
  obtain ⟨j,hj,conds⟩ := pointwise K φ y param (vanish Z z) (vanish W w) (vanish G on)
  rw [pderiv_map,value] at hj
  refine ⟨j,fun mem ↦ hj ((terminalResidueMap_eq_zero p _).2 mem),?_⟩
  exact conds.imp (fun hn hm ↦ hn ((terminalResidueMap_eq_zero p _).2 hm)) id

variable {m : ℕ} {B : Type} [CommRing B]

theorem terminalMonomial_map (φ : R →+* B) (a b : ℕ) :
    map φ (terminalMonomial (m:=m) a b) = terminalMonomial a b := by
  simp [terminalMonomial]

theorem terminalNumerator_map (φ : R →+* B) (i : Fin (m+1)) (F : Poly R (m+1)) (d : ℕ) (Z : Poly R (m+2)) :
    map φ (terminalNumerator i F d Z) = terminalNumerator i (map φ F) d (map φ Z) := by
  have hv (l : Fin (m+2)) : map φ (terminalSpatialVector i Z l) = terminalSpatialVector i (map φ Z) l := by
    cases l using Fin.cases with
    | zero => simp [terminalSpatialVector]
    | succ j => obtain rfl | ⟨j,rfl⟩ := Fin.eq_self_or_eq_succAbove i j <;> simp [terminalSpatialVector]
  have eq : (map φ).comp (aeval (R:=R) (terminalSpatialVector i Z)).toRingHom =
      (aeval (R:=B) (terminalSpatialVector i (map φ Z))).toRingHom.comp (map φ) := by
    ext c l
    · simp
    · simp [hv]
  unfold terminalNumerator
  rw [←familyNumerator_map]
  exact DFunLike.congr_fun eq _

private theorem mapTerminalExpressions {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T)
    (H M W : S) (r : ℕ) : φ (M*(1-W^r)-H) = φ M*(1-(φ W)^r)-φ H ∧
      φ ((1-W^r)-H*M) = (1-(φ W)^r)-φ H*φ M := by simp only [map_sub,map_mul,map_one,map_pow,and_self]

theorem terminalPhaseEquation_map (φ : R →+* B) (flipped : Bool) (H M W : Poly R (m+2)) (r : ℕ) :
    map φ (terminalPhaseEquation flipped H M W r) =
      terminalPhaseEquation flipped (map φ H) (map φ M) (map φ W) r := by
  cases flipped
  · exact (mapTerminalExpressions (map φ) H M W r).2
  · exact (mapTerminalExpressions (map φ) H M W r).1

/-- The actual universal terminal polynomial in each of the two Euclidean
orientations has the common tangent minor at every prime over double
infinity and a good parameter. -/
theorem terminalPhase_primeDerivative (k : Type) [Field k] (i : Fin (m+1)) (d r : ℕ) (positive : 0 < r)
    (a b c e s t : ℕ) (cop : a.Coprime b) (flipped : Bool) :
    let R₀ := CoeffRing k (m+1) (d+1)
    let F₀ := universalPhase k (m+1) (d+1)
    let Z : Poly R₀ (m+2) := terminalMonomial c e
    let W : Poly R₀ (m+2) := terminalMonomial s t
    let M : Poly R₀ (m+2) := terminalMonomial a b
    let G := terminalPhaseEquation flipped (terminalNumerator i F₀ (d+1) Z) M W r
    ∀ (p : PrimeSpectrum (Poly R₀ (m+2))), Spec.algebraMap R₀ (Poly R₀ (m+2)) p ∈ parameterOpen k m d →
      Z ∈ p.asIdeal → W ∈ p.asIdeal → G ∈ p.asIdeal →
      ∃ j, pderiv j G ∉ p.asIdeal ∧ (X j ∉ p.asIdeal ∨ ∃ l : Fin m, j = l.succ.succ) := by
  intro R₀ F₀ Z W M G
  apply terminalFlatPrimeDerivative (parameterOpen k m d) Z W G
  intro K _ _ φ y good vz vw on
  let F := map φ F₀
  let := (φ.comp C).toAlgebra
  have degree : F.totalDegree ≤ d+1 := by
    change (map φ (affineFromCoefficients _)).totalDegree ≤ _
    rw [map_affineFromCoefficients]
    exact degree_affineFromCoefficients _
  have goodF : Spec.map (CommRingCat.ofHom (coefficients k (m+1) (d+1) F).toRingHom)
      (IsLocalRing.closedPoint K) ∈ parameterOpen k m d := by
    rwa [coefficients_of_universalSpecialization k (m+1) (d+1) φ]
  simp only [G,Z,W,M,terminalPhaseEquation_map,terminalNumerator_map,terminalMonomial_map] at vz vw on ⊢
  exact terminalPhase_transverse k i F d r positive degree goodF a b c e s t cop flipped y vz vw on

/-- The two arithmetic hypotheses of the terminal Jacobian calculation
for the original Artin–Schreier exponent. -/
theorem terminalDegree_cardCoprime (k : Type) [Field k] [Fintype k] {d : ℕ} (cop : d.Coprime (ringChar k)) :
    d.Coprime (Fintype.card k) ∧ 0 < Fintype.card k - 1 := by
  obtain ⟨e,_,h⟩ := FiniteField.card k (ringChar k)
  exact ⟨h ▸ cop.pow_right _,Nat.sub_pos_of_lt Fintype.one_lt_card⟩

end DimensionGrowth.WeilDeformation
