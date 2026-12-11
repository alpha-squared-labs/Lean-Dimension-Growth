/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHyperplanes
public import DimensionGrowth.Statements.Flags
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.IndependentRadicalPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Nullstellensatz

/-! The common factor in the quadric-span count in effective rank at least ten is intrinsic to one
marked flag. Two distinct hyperplane factors would make all its quadratic directional derivatives
proportional. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem hyperplaneCommonDivisor {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
    (U : Submodule k (Vec k (n+1))) (dim : finrank k U = n) :
    ∃ L : Poly k (n+1), L.totalDegree = 1 ∧ Prime L ∧ (U : Set _) = {x | eval x L = 0} ∧
      ∀ P : Poly k (n+1), (∀ x ∈ U, eval x P = 0) → L ∣ P := by
  obtain ⟨L,degree,pr,_,locus⟩ := hyperplaneFactor U dim 0 (by simp)
  let I := Ideal.span {L}
  have prime : I.IsPrime := (Ideal.span_singleton_prime pr.ne_zero).mpr pr
  have zero : zeroLocus k I = (U : Set _) := by
    rw [locus,show I = Ideal.span {L} from rfl,zeroLocus_span]
    ext x
    simp [MvPolynomial.aeval_eq_eval]
  refine ⟨L,degree,pr,locus,?_⟩
  intro P h
  have mem : P ∈ vanishingIdeal k (zeroLocus k I) := zero ▸ h
  rw [vanishingIdeal_zeroLocus_eq_radical,prime.radical] at mem
  exact Ideal.mem_span_singleton.mp mem

/-- If at least two directions of A survive the vector vertex, the
quadratic polars along A have at most one common hyperplane. -/
theorem quadricRadical_commonHyperplane_unique {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) (A J W : Submodule k (Vec k n))
    (active : n+2 ≤ effective F + finrank k A) (jdim : finrank k J + 1 = n) (wdim : finrank k W + 1 = n)
    (factorJ : ∀ a ∈ A, ∀ t ∈ J, eval t (polar F a) = 0)
    (factorW : ∀ a ∈ A, ∀ t ∈ W, eval t (polar F a) = 0) : W = J := by
  cases n with
  | zero => omega
  | succ n =>
    by_contra different
    obtain ⟨L,dl,primeL,zL,divL⟩ := hyperplaneCommonDivisor J (Nat.add_right_cancel jdim)
    obtain ⟨M,dm,primeM,zM,divM⟩ := hyperplaneCommonDivisor W (Nat.add_right_cancel wdim)
    have distinct : ¬ M ∣ L := by
      rintro ⟨P,eq⟩
      apply different
      apply Submodule.eq_of_le_of_finrank_eq _ (by omega)
      intro x hx
      apply (Set.ext_iff.mp zL x).mpr
      change eval x L = 0
      rw [eq,map_mul,show eval x M = 0 from (Set.ext_iff.mp zM x).mp hx,zero_mul]
    have scalar (a : Vec k (n+1)) (ha : a ∈ A) : ∃ c : k, polar F a = c • (L*M) := by
      by_cases zero : polar F a = 0
      · exact ⟨0,by simp [zero]⟩
      obtain ⟨P,eq⟩ := divL _ (factorJ a ha)
      have md := divM _ (factorW a ha)
      rw [eq] at md
      obtain ⟨V,ev⟩ := (primeM.dvd_or_dvd md).resolve_left distinct
      have nzP : P ≠ 0 := fun h ↦ zero (by simp [eq,h])
      have nzV : V ≠ 0 := fun h ↦ nzP (by simp [ev,h])
      have degree := (cubicPolar_homogeneous hom a).totalDegree_le
      rw [eq,totalDegree_mul_of_isDomain primeL.ne_zero nzP,ev,totalDegree_mul_of_isDomain primeM.ne_zero nzV,dl,dm] at degree
      have const := totalDegree_eq_zero_iff_eq_C.mp (show V.totalDegree = 0 by omega)
      exact ⟨_,by rw [eq,ev,const,smul_eq_C_mul]; ring⟩
    obtain ⟨a,ha,b,hb,li⟩ := radicalPolars_independent F A active
    obtain ⟨c,ca⟩ := scalar a ha
    obtain ⟨d,db⟩ := scalar b hb
    have ind := linearIndependent_fin2.mp li
    have nd : d ≠ 0 := fun hd ↦ ind.1 (by change polar F b = 0; simp [db,hd])
    apply ind.2 (c/d)
    change (c/d) • polar F b = polar F a
    rw [db,ca,smul_smul,div_mul_cancel₀ _ nd]

/-- For a fully effective residue-field cubic the three-dimensional
marked radical therefore deletes precisely the conjugates of its one
common factor. No uniqueness certificate is required from the caller. -/
theorem quadricEndpointOpen_eq_factorOrbit {k : Type} [Field k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (full : effective F = n)
    (A H J : Submodule (Alg k) (Vec (Alg k) n)) (three : finrank (Alg k) A = 3)
    (jdim : finrank (Alg k) J+1=n) (off : J≠H)
    (factor : ∀ a ∈ A, ∀ x ∈ J, eval x (polar (geometric F) a) = 0) :
    quadricEndpointOpen (geometric F) A H 4 =
      {x | x ∉ H ∧ ∀ σ : Alg k ≃ₐ[k] Alg k, x ∉ extendVec σ.toRingHom '' (J : Set _)} := by
  have eff : effective (geometric F) = n := (effective_baseChange (E:=Alg k) F).trans full
  have active : n+2 ≤ effective (geometric F) + finrank (Alg k) A := by rw [eff,three]; omega
  ext x
  constructor
  · exact fun hx ↦ ⟨hx.1,hx.2 J rfl three jdim off factor⟩
  · intro hx
    refine ⟨hx.1,?_⟩
    intro W _ _ wd _ van
    rw [quadricRadical_commonHyperplane_unique (hom.map _) A J W active jdim wd factor van]
    exact hx.2

end DimensionGrowth
