/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionGridContent
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionCongruences
import Mathlib.GroupTheory.Index
import Mathlib.Data.Set.Card.Arithmetic

public import DimensionGrowth.Sharp.QuarticGrid
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionResidueColumns

/-! Quartic version of SectionResidueColumns.  -/

@[expose] public noncomputable section
open MvPolynomial NumberField UniqueFactorizationMonoid
namespace DimensionGrowth
/-- The complementary coordinates parameterize all lines in the finite
quotient. Each varying coordinate has the scalar prime-power bound. -/
theorem sectionQuartic_primePowerResidues {K : Type} [Field K] [NumberField K] {n : ℕ}
    (Q : Poly (𝓞 K) (n+1)) (hom : Q.IsHomogeneous 4)
    (p : Ideal (𝓞 K)) [p.IsPrime] (np : p ≠ ⊥) (u : Vec (𝓞 K) (n+1))
    (last : u (Fin.last n) = 1) {a k e : ℕ} (leading : eval u Q ∉ p^(a+1))
    (hk : 0 < k) (he : k ≤ e) (depth : a+4*(k-1) < e) :
    (sectionResidueZeros Q (p^e)).ncard ≤ (p.absNorm^e)^n * (4*p.absNorm^(e-k)) := by
  classical
  let I := p^e
  let S := 𝓞 K ⧸ I
  let := Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero e np)
  let := Fintype.ofFinite S
  let r := Ideal.Quotient.mk I
  let lift (z : S) := (Ideal.Quotient.mk_surjective z).choose
  have repr (z : S) : r (lift z) = z := (Ideal.Quotient.mk_surjective z).choose_spec
  let key (x : Vec S (n+1)) (i : Fin n) := x i.castSucc - x (Fin.last n)*r (u i.castSucc)
  let line (b : Vec S n) : Vec (𝓞 K) (n+1) := Fin.snoc (fun i ↦ lift (b i)) 0
  have recover (x : Vec S (n+1)) :
      r ∘ (lift (x (Fin.last n)) • u + line (key x)) = x := by
    funext i
    cases i using Fin.lastCases with
    | last => simp [line, last, repr, Pi.smul_apply]
    | cast i => simp [line, key, repr, Pi.smul_apply]
  let Z := (sectionResidueZeros Q I).toFinite.toFinset
  have each (b : Vec S n) : (Z.filter (fun x ↦ key x = b)).card ≤ 4*p.absNorm^(e-k) := by
    obtain ⟨g, upper, coeff, value⟩ := sectionQuartic_parallelLine hom u (line b)
    have ne : eval u Q ≠ 0 := fun h ↦ leading (h ▸ (p^(a+1)).zero_mem)
    have deg : g.natDegree = 4 := upper.antisymm (Polynomial.le_natDegree_of_ne_zero (coeff ▸ ne))
    have lc : g.leadingCoeff = eval u Q := by rwa [Polynomial.leadingCoeff, deg]
    let roots := {z : S | (g.map r).eval z = 0}
    have fits (x) (hx : x ∈ Z.filter (fun x ↦ key x = b)) : x (Fin.last n) ∈ roots := by
      obtain ⟨inside, keyEq⟩ := Finset.mem_filter.mp hx
      have zero := (sectionResidueZeros Q I).toFinite.mem_toFinset.mp inside
      change (g.map r).eval (x (Fin.last n)) = 0
      rw [← repr (x (Fin.last n)), Polynomial.eval_map_apply, value, ← keyEq,
        MvPolynomial.map_eval, recover]
      exact zero
    have injected := Finset.card_le_card_of_injOn (fun x : Vec S (n+1) ↦ x (Fin.last n))
      (t := roots.toFinite.toFinset) (fun x h ↦ roots.toFinite.mem_toFinset.mpr (fits x h)) (by
        intro x hx y hy eq
        change x (Fin.last n) = y (Fin.last n) at eq
        have ax := (Finset.mem_filter.mp hx).2
        have ay := (Finset.mem_filter.mp hy).2
        exact (recover x).symm.trans ((show
          r ∘ (lift (x (Fin.last n)) • u + line (key x)) =
          r ∘ (lift (y (Fin.last n)) • u + line (key y)) by rw [eq, ax, ay]).trans (recover y)))
    have count := primePower_polynomial_residues p np g (lc ▸ leading) hk he (deg.symm ▸ depth)
    rw [deg] at count
    exact injected.trans ((Set.ncard_eq_toFinset_card roots roots.toFinite).symm.le.trans count)
  have card : Fintype.card S = p.absNorm^e := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard, map_pow]
  calc
    _ = Z.card := Set.ncard_eq_toFinset_card _ _
    _ = ∑ b : Vec S n, (Z.filter (fun x ↦ key x = b)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
    _ ≤ ∑ _b : Vec S n, 4*p.absNorm^(e-k) := Finset.sum_le_sum (fun b _ ↦ each b)
    _ = _ := by simp [card]

private theorem fourthResidue_budget {z q n a e k : ℕ} (hq : 0 < q)
    (count : z ≤ (q^e)^n * (4*q^(e-k))) (he : k ≤ e) (saved : e ≤ a+4*k) :
    z^4 * q^e ≤ 256 * q^a * ((q^e)^(n+1))^4 := by
  calc
    _ ≤ ((q^e)^n * (4*q^(e-k)))^4 * q^e := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left count 4)
    _ = 256 * ((q^e)^n)^4 * q^((e-k)*4+e) := by rw [pow_add, pow_mul]; ring
    _ ≤ 256 * ((q^e)^n)^4 * q^(e*4+a) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (by omega))
    _ = _ := by rw [pow_add, pow_mul, pow_succ (q^e) n]; ring

/-- Taking fourth powers of the one-column count removes the ceiling in the local depth.
The loss at bad primes is exactly one factor of the grid-content norm
when the local bounds are multiplied. -/
theorem sectionQuartic_primePowerDensity {K : Type} [Field K] [NumberField K] {n : ℕ}
    (Q : Poly (𝓞 K) (n+1)) (hom : Q.IsHomogeneous 4) (nz : quarticGridContent Q ≠ ⊥)
    (p : Ideal (𝓞 K)) [p.IsPrime] (np : p ≠ ⊥) (e : ℕ) :
    (sectionResidueZeros Q (p^e)).ncard^4 * (p^e).absNorm ≤
      256 * p.absNorm^((normalizedFactors (quarticGridContent Q)).count p) *
        ((p^e).absNorm^(n+1))^4 := by
  classical
  let a := (normalizedFactors (quarticGridContent Q)).count p
  have pos := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp np)
  simp only [map_pow]
  by_cases deep : a < e
  · let k := (e-a+3)/4
    obtain ⟨u, leading⟩ := quarticGridContent_direction Q nz p np
    have hk : 0 < k := by dsimp only [k]; omega
    have he : k ≤ e := by dsimp only [k]; omega
    have bound := sectionQuartic_primePowerResidues Q hom p np (affineChartGridPoint _ u)
      (Fin.snoc_last ..) leading hk he (show a+4*(k-1) < e by dsimp only [k]; omega)
    exact fourthResidue_budget pos bound he (show e ≤ a+4*k by dsimp only [k]; omega)
  · let := Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero e np)
    have raw := Set.ncard_le_ncard (Set.subset_univ (sectionResidueZeros Q (p^e)))
    rw [Set.ncard_univ, Nat.card_fun, Nat.card_fin, ← Ideal.absNorm_eq_natCard, map_pow] at raw
    apply fourthResidue_budget (k := 0) pos _ (Nat.zero_le _) (by omega : e ≤ a+4*0)
    rw [Nat.sub_zero]
    exact raw.trans (by rw [pow_succ]; gcongr; omega)

end DimensionGrowth
