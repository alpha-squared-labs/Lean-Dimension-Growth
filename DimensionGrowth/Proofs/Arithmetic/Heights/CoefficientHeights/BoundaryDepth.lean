/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Flags
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! The valuation calculation at an ordinary residue class in the strong coefficient-height cutoff. -/

public noncomputable section
open IsLocalRing MvPolynomial
namespace DimensionGrowth

/-- Once the last coordinate and the value of the quadratic vanish in the
residue field, the binary common-root test forces every coordinate to vanish. -/
private theorem boundary_coordinates_mem {R : Type*} [CommRing R] [IsLocalRing R]
    (q c : Poly R 3)
    (hbinary : ∀ a : Vec (ResidueField R) 2, a ≠ 0 →
      eval (Fin.snoc a 0) (map (residue R) q) ≠ 0 ∨
      eval (Fin.snoc a 0) (map (residue R) c) ≠ 0)
    (x : Vec R 3) (hlast : x 2 ∈ maximalIdeal R)
    (hq : eval x q ∈ maximalIdeal R) (hc : eval x c = 0) :
    ∀ i, x i ∈ maximalIdeal R := by
  let a : Vec (ResidueField R) 2 := fun i ↦ residue R (x i.castSucc)
  have he : residue R ∘ x = Fin.snoc a 0 := by
    funext i
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, show Fin.last 2 = (2 : Fin 3) by decide]
      exact (residue_eq_zero_iff _).mpr hlast
    | cast i => simp [a]
  have ha : a = 0 := by
    by_contra hn
    have hq' := (residue_eq_zero_iff _).mpr hq
    have hc' := congrArg (residue R) hc
    rw [map_eval, he] at hq'
    rw [map_eval, he, map_zero] at hc'
    exact (hbinary a hn).elim (· hq') (· hc')
  intro i
  apply (residue_eq_zero_iff _).mp
  change (residue R ∘ x) i = 0
  rw [he, ha]
  induction i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc, Pi.zero_apply]

/-- The induction on the prime-ideal exponent works with the original
tangent functional, before choosing any coordinates for its kernel. -/
theorem boundaryDepth_dvr_forms {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (l : Poly R 3) (hl : l.IsHomogeneous 1)
    (q c : Poly R 3) (hq : q.IsHomogeneous 2) (hc : c.IsHomogeneous 3)
    (ordinary : ∀ x : Vec R 3, eval x l ∈ maximalIdeal R → eval x q ∈ maximalIdeal R →
      eval x c = 0 → ∀ i, x i ∈ maximalIdeal R)
    (r : ℕ) (x : Vec R 3) (hlast : eval x l ∈ maximalIdeal R ^ r)
    (hval : eval x q ∈ maximalIdeal R ^ r) (hzero : eval x c = 0) :
    ∀ i, x i ^ 2 ∈ maximalIdeal R ^ r := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have mem (n : ℕ) (a : R) : a ∈ maximalIdeal R ^ n ↔ ϖ^n ∣ a := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  induction r using Nat.strong_induction_on generalizing x with
  | ind r ih =>
    cases r with
    | zero => simp
    | succ n =>
      have first := Ideal.pow_le_pow_right (I := maximalIdeal R) (Nat.succ_le_succ (Nat.zero_le n))
      rw [pow_one] at first
      have hall := ordinary x (first hlast) (first hval) hzero
      cases n with
      | zero =>
        simpa only [Nat.zero_add, pow_one, pow_two] using fun i ↦ (maximalIdeal R).mul_mem_left (x i) (hall i)
      | succ s =>
        have hd (i) : ϖ ∣ x i := by
          simpa only [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] using hall i
        choose y hy using hd
        have hxy : x = ϖ • y := funext hy
        have cancel (d : ℕ) {a : R} (h : ϖ^(s+d) ∣ ϖ^d * a) : ϖ^s ∣ a := by
          rw [add_comm, pow_add] at h
          exact (mul_dvd_mul_iff_left (pow_ne_zero _ hϖ.ne_zero)).mp h
        have hyq : eval y q ∈ maximalIdeal R ^ s := by
          apply (mem _ _).mpr
          apply cancel 2
          simpa only [hxy, hq.eval_smul] using (mem _ _).mp hval
        have hyc : eval y c = 0 := by
          rw [hxy, hc.eval_smul] at hzero
          exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hϖ.ne_zero)
        have hylast : eval y l ∈ maximalIdeal R ^ s := by
          apply (mem _ _).mpr
          apply cancel 1
          have div := (pow_dvd_pow ϖ (by omega : s+1 ≤ s+2)).trans ((mem _ _).mp hlast)
          simpa only [hxy,hl.eval_smul] using div
        intro i
        have hi := (mem s _).mp (ih s (by omega) y hylast hyq hyc i)
        apply (mem _ _).mpr
        rw [hy, mul_pow, show s+1+1 = 2+s by omega, pow_add]
        exact mul_dvd_mul_left _ hi

/-- The last-coordinate version in the displayed tangent chart. -/
theorem boundaryDepth_dvr {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (q c : Poly R 3) (hq : q.IsHomogeneous 2) (hc : c.IsHomogeneous 3)
    (hbinary : ∀ a : Vec (ResidueField R) 2, a ≠ 0 →
      eval (Fin.snoc a 0) (map (residue R) q) ≠ 0 ∨
      eval (Fin.snoc a 0) (map (residue R) c) ≠ 0)
    (r : ℕ) (x : Vec R 3) (hlast : x 2 ∈ maximalIdeal R ^ r)
    (hval : eval x q ∈ maximalIdeal R ^ r) (hzero : eval x c = 0) :
    ∀ i, x i ^ 2 ∈ maximalIdeal R ^ r := by
  apply boundaryDepth_dvr_forms (X 2) (isHomogeneous_X R _) q c hq hc _ r x (by simpa using hlast) hval hzero
  intro y last
  exact boundary_coordinates_mem q c hbinary y (by simpa using last)

/-- Transfer the geometric common-root test to the residue field of an
extension prime, apply the DVR calculation, and contract the power of the
maximal ideal to the original Dedekind domain. -/
theorem boundaryDepth_forms_atPrime {O R k : Type*} [CommRing O] [CommRing R] [IsDedekindDomain R]
    [Field k] (red : O →+* k) (surj : Function.Surjective red) (j : O →+* R)
    (P : Ideal R) [P.IsPrime] (hp : P ≠ ⊥) [Finite (R ⧸ P)] (hcomap : P.comap j = RingHom.ker red)
    (l q c : Poly O 3) (hl : l.IsHomogeneous 1) (hq : q.IsHomogeneous 2) (hc : c.IsHomogeneous 3)
    (ordinary : ∀ a : Vec (Alg k) 3, eval a (geometric (map red l)) = 0 →
      eval a (geometric (map red q)) = 0 → eval a (geometric (map red c)) = 0 → a = 0)
    (r : ℕ) (x : Vec R 3) (hlast : eval₂ j x l ∈ P^r)
    (hval : eval₂ j x q ∈ P^r) (hzero : eval₂ j x c = 0) :
    ∀ i, x i ^ 2 ∈ P^r := by
  let S := Localization.AtPrime P
  let φ := algebraMap R S
  let ρ := algebraMap R P.ResidueField
  let θ := ρ.comp j
  let : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hp
  let : IsDiscreteValuationRing S :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hp S
  have hk : RingHom.ker red ≤ RingHom.ker θ := by
    intro a ha
    rw [← hcomap] at ha
    exact Ideal.algebraMap_residueField_eq_zero.mpr ha
  let ι := red.liftOfSurjective surj ⟨θ, hk⟩
  let : Algebra k P.ResidueField := ι.toAlgebra
  let τ : P.ResidueField →ₐ[k] Alg k := IsAlgClosed.lift
  let f := φ.comp j
  have hf : τ.toRingHom.comp ((residue S).comp f) = (algebraMap k (Alg k)).comp red := by
    ext a
    change τ (θ a) = algebraMap k (Alg k) (red a)
    rw [← red.liftOfSurjective_comp_apply surj ⟨θ, hk⟩ a]
    exact τ.commutes _
  have hb (v : Vec S 3) (hL : eval v (map f l) ∈ maximalIdeal S)
      (hQ : eval v (map f q) ∈ maximalIdeal S) (hC : eval v (map f c) = 0) :
      ∀ i, v i ∈ maximalIdeal S := by
    let b : Vec (Alg k) 3 := τ ∘ residue S ∘ v
    have he (g : Poly O 3) : τ (residue S (eval v (map f g))) = eval b (geometric (map red g)) := by
      rw [map_eval,← AlgHom.coe_toRingHom,map_eval]
      simp only [geometric,map_map]
      exact congrArg (fun ψ : O →+* Alg k ↦ eval b (map ψ g)) hf
    have vanishes (g : Poly O 3) (val : eval v (map f g) ∈ maximalIdeal S) :
        eval b (geometric (map red g)) = 0 := by rw [← he,(residue_eq_zero_iff _).mpr val,map_zero]
    have ob := ordinary b (vanishes _ hL) (vanishes _ hQ) (vanishes _ (hC ▸ (maximalIdeal S).zero_mem))
    intro i
    exact (residue_eq_zero_iff _).mp (τ.injective ((congrFun ob i).trans τ.map_zero.symm))
  have mem (a : R) : a ∈ P^r ↔ φ a ∈ maximalIdeal S ^ r := by
    rw [← IsLocalization.AtPrime.under_maximalIdeal_pow P S]
    rfl
  have hev (g : Poly O 3) : φ (eval₂ j x g) = eval (φ ∘ x) (map f g) := by
    rw [eval_map, ← coe_eval₂Hom, map_eval₂Hom]
    rfl
  have H := boundaryDepth_dvr_forms (map f l) (hl.map f) (map f q) (map f c) (hq.map f) (hc.map f)
    hb r (φ ∘ x) ((hev l) ▸ (mem _).mp hlast) ((hev q) ▸ (mem _).mp hval) (by rw [← hev, hzero, map_zero])
  intro i
  exact (mem _).mpr (by simpa only [map_pow, Function.comp_apply] using H i)

theorem boundaryDepth_atPrime {O R k : Type*} [CommRing O] [CommRing R] [IsDedekindDomain R]
    [Field k] (red : O →+* k) (surj : Function.Surjective red) (j : O →+* R)
    (P : Ideal R) [P.IsPrime] (hp : P ≠ ⊥) [Finite (R ⧸ P)] (hcomap : P.comap j = RingHom.ker red)
    (q c : Poly O 3) (hq : q.IsHomogeneous 2) (hc : c.IsHomogeneous 3)
    (hbinary : ∀ a : Vec (Alg k) 2, a ≠ 0 →
      eval (Fin.snoc a 0) (geometric (map red q)) ≠ 0 ∨
      eval (Fin.snoc a 0) (geometric (map red c)) ≠ 0)
    (r : ℕ) (x : Vec R 3) (hlast : x 2 ∈ P^r)
    (hval : eval₂ j x q ∈ P^r) (hzero : eval₂ j x c = 0) :
    ∀ i, x i ^ 2 ∈ P^r := by
  apply boundaryDepth_forms_atPrime red surj j P hp hcomap (X 2) q c (isHomogeneous_X O _) hq hc _
    r x (by simpa using hlast) hval hzero
  intro a last vq vc
  have last' : a (Fin.last 2) = 0 := by simpa [geometric] using last
  let b := Fin.init a
  have ab : Fin.snoc b 0 = a := by rw [← last',Fin.snoc_init_self]
  have bz : b = 0 := by
    by_contra ne
    exact (hbinary b ne).elim (fun h ↦ h (ab ▸ vq)) (fun h ↦ h (ab ▸ vc))
  rw [← ab,bz]
  funext i
  cases i using Fin.lastCases <;> simp only [Fin.snoc_last,Fin.snoc_castSucc,Pi.zero_apply]

/-- On the generic hyperplane at infinity the surface equation is precisely
the uniformizer times the cubic Taylor form in the scaled coordinates. -/
theorem boundaryModel_at_infinity {O : Type} {R : Type*} [CommRing O] [CommRing R]
    (j : O →+* R) (π : O) (q c : Poly O 3) (z : Vec R 4) (hz : z 0 = 0) :
    eval₂ j z (boundaryModel π q c) = j π * eval₂ j ![z 1, z 2, j π * z 3] c := by
  let φ := eval₂Hom j z
  change φ (boundaryModel π q c) = _
  simp only [boundaryModel, map_add, map_mul, eval₂Hom_X', eval₂Hom_C, φ, hz, zero_mul, zero_add]
  rw [map_eval₂Hom, eval₂Hom_comp_C]
  have he : (fun i ↦ φ ((![X 1, X 2, C π * X 3] : Fin 3 → Poly O 4) i)) =
      ![z 1, z 2, j π * z 3] := by
    funext i
    fin_cases i <;> simp [φ]
  rw [show (fun i ↦ (eval₂Hom j z) ((![X 1, X 2, C π * X 3] : Fin 3 → Poly O 4) i)) = _ from he]
  rfl

/-- At a geometric boundary point of the flat model, the divisibility of
the quadratic Taylor value is the only additional input to the depth bound.
The cubic equation, the nonzero extension prime and its finite residue field
are deduced for the very same point. -/
theorem ordinaryBoundaryDepth_of_quadratic
    {K k E : Type} [Field K] [NumberField K] [Field k] [Field E] [NumberField E] [Algebra K E]
    (red : Integers K →+* k) (surj : Function.Surjective red)
    (π : Integers K) (hπ : π ≠ 0) (q c : Poly (Integers K) 3)
    (hq : q.IsHomogeneous 2) (hc : c.IsHomogeneous 3)
    (hbinary : ∀ a : Vec (Alg k) 2, a ≠ 0 →
      eval (Fin.snoc a 0) (geometric (map red q)) ≠ 0 ∨
      eval (Fin.snoc a 0) (geometric (map red c)) ≠ 0)
    (I : Ideal (Poly K 4))
    (hm : map (algebraMap (Integers K) K) (boundaryModel π q c) ∈ I)
    (j : Integers K →+* Integers E) (hj : ∀ a : Integers K, (j a : E) = algebraMap K E a.val)
    (P : Ideal (Integers E)) [P.IsPrime] (hcomap : P.comap j = RingHom.ker red)
    (r : ℕ) (hr : 1 ≤ r) (hpr : j π ∈ P^r) (z : Vec (Integers E) 4)
    (h0 : z 0 = 0) (hz : (fun i ↦ ((z i : Integers E) : E)) ∈ zeroLocus E I)
    (hval : eval₂ j ![z 1, z 2, j π * z 3] q ∈ P^r) :
    z 1 ^ 2 ∈ P^r ∧ z 2 ^ 2 ∈ P^r := by
  let φ := algebraMap (Integers E) E
  have hjπ : j π ≠ 0 := by
    intro h
    have hv := hj π
    rw [h] at hv
    exact hπ (by simpa using hv.symm)
  have hp : P ≠ ⊥ := by
    have h := Ideal.pow_le_pow_right (I := P) hr hpr
    rw [pow_one] at h
    exact fun hb ↦ hjπ (Ideal.mem_bot.mp (hb ▸ h))
  let : Finite (Integers E ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P hp
  have he : φ.comp j = (algebraMap K E).comp (algebraMap (Integers K) K) := RingHom.ext hj
  have hmodel : eval₂ j z (boundaryModel π q c) = 0 := by
    apply (map_eq_zero_iff φ (IsFractionRing.injective (Integers E) E)).mp
    rw [← coe_eval₂Hom, map_eval₂Hom, he]
    simpa only [aeval_def, eval₂_map, coe_eval₂Hom] using hz _ hm
  rw [boundaryModel_at_infinity j π q c z h0] at hmodel
  have H := boundaryDepth_atPrime red surj j P hp hcomap q c hq hc hbinary r
    ![z 1, z 2, j π * z 3] ((P^r).mul_mem_right _ hpr) hval
    ((mul_eq_zero.mp hmodel).resolve_left hjπ)
  exact ⟨H 0, H 1⟩

end DimensionGrowth
