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

/-! Count one whole column modulo a prime power. The shear can be chosen
in the integer ring separately for each prime. -/

@[expose] public noncomputable section
open MvPolynomial NumberField UniqueFactorizationMonoid
namespace DimensionGrowth

def sectionResidueZeros {R : Type} [CommRing R] {m : ℕ} (Q : Poly R m) (I : Ideal R) :
    Set (Vec (R ⧸ I) m) := {x | eval x (MvPolynomial.map (Ideal.Quotient.mk I) Q) = 0}

private theorem primePower_fibre_card {K : Type} [Field K] [NumberField K]
    (p : Ideal (𝓞 K)) (np : p ≠ ⊥) {k e : ℕ} (he : k ≤ e) (t : 𝓞 K ⧸ p^k) :
    {z : 𝓞 K ⧸ p^e | Ideal.Quotient.factor (Ideal.pow_le_pow_right he : p^e ≤ p^k) z = t}.ncard
      = p.absNorm^(e-k) := by
  classical
  let := Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero e np)
  let := Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero k np)
  let := Fintype.ofFinite (𝓞 K ⧸ p^e)
  let := Fintype.ofFinite (𝓞 K ⧸ p^k)
  let f := Ideal.Quotient.factor (Ideal.pow_le_pow_right he : p^e ≤ p^k)
  let fibre (y : 𝓞 K ⧸ p^k) := Finset.univ.filter (fun z ↦ f z = y)
  have same (y) : (fibre y).card = (fibre t).card :=
    AddMonoidHom.card_fiber_eq_of_mem_range f.toAddMonoidHom
      (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right he) y)
      (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right he) t)
  have card (i : ℕ) [Fintype (𝓞 K ⧸ p^i)] : Fintype.card (𝓞 K ⧸ p^i) = p.absNorm^i := by
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard, map_pow]
  have total : p.absNorm^e = p.absNorm^k * (fibre t).card := calc
    _ = (Finset.univ : Finset (𝓞 K ⧸ p^e)).card := by simp [card]
    _ = ∑ y, (fibre y).card := Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
    _ = _ := by simp only [same, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul, Nat.cast_id]
  have normPos := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp np)
  have result : (fibre t).card = p.absNorm^(e-k) := Nat.eq_of_mul_eq_mul_left (pow_pos normPos k)
    (total.symm.trans (by rw [← pow_add, Nat.add_sub_of_le he]))
  simpa [fibre, Set.ncard_eq_toFinset_card', f] using result

/-- All lifts of the at most d root classes to modulus p^e, including at
primes of positive leading-coefficient valuation. -/
theorem primePower_polynomial_residues {K : Type} [Field K] [NumberField K]
    (p : Ideal (𝓞 K)) [p.IsPrime] (np : p ≠ ⊥) (g : Polynomial (𝓞 K))
    {a k e : ℕ} (leading : g.leadingCoeff ∉ p^(a+1)) (hk : 0 < k) (he : k ≤ e)
    (depth : a+g.natDegree*(k-1) < e) :
    {z : 𝓞 K ⧸ p^e | (g.map (Ideal.Quotient.mk (p^e))).eval z = 0}.ncard ≤
      g.natDegree * p.absNorm^(e-k) := by
  classical
  let := Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero e np)
  let r := Ideal.Quotient.mk (p^e)
  let f := Ideal.Quotient.factor (Ideal.pow_le_pow_right he : p^e ≤ p^k)
  let T (y : 𝓞 K) := {z : 𝓞 K ⧸ p^e | f z = Ideal.Quotient.mk (p^k) y}
  obtain ⟨S, size, cover⟩ := primePower_polynomial_root_cover p np a (k-1) g leading
  have sub : {z | (g.map r).eval z = 0} ⊆ ⋃ y ∈ S, T y := by
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    change (g.map r).eval (r x) = 0 at hz
    rw [Polynomial.eval_map_apply] at hz
    obtain ⟨y, hy, hit⟩ := cover x (Ideal.pow_le_pow_right depth (Ideal.Quotient.eq_zero_iff_mem.mp hz))
    refine Set.mem_iUnion₂.mpr ⟨y, hy, ?_⟩
    change Ideal.Quotient.mk _ x = Ideal.Quotient.mk _ y
    exact Ideal.Quotient.eq.mpr (by simpa only [Nat.sub_add_cancel hk] using hit)
  calc
    _ ≤ (⋃ y ∈ S, T y).ncard := Set.ncard_le_ncard sub
    _ ≤ ∑ y ∈ S, (T y).ncard := S.set_ncard_biUnion_le T
    _ = S.card * p.absNorm^(e-k) := by
      simp [T, f, primePower_fibre_card p np he]
    _ ≤ _ := Nat.mul_le_mul_right _ size

/-- The complementary coordinates parameterize all lines in the finite
quotient. Each varying coordinate has the scalar prime-power bound. -/
theorem sectionCubic_primePowerResidues {K : Type} [Field K] [NumberField K] {n : ℕ}
    (Q : Poly (𝓞 K) (n+1)) (hom : Q.IsHomogeneous 3)
    (p : Ideal (𝓞 K)) [p.IsPrime] (np : p ≠ ⊥) (u : Vec (𝓞 K) (n+1))
    (last : u (Fin.last n) = 1) {a k e : ℕ} (leading : eval u Q ∉ p^(a+1))
    (hk : 0 < k) (he : k ≤ e) (depth : a+3*(k-1) < e) :
    (sectionResidueZeros Q (p^e)).ncard ≤ (p.absNorm^e)^n * (3*p.absNorm^(e-k)) := by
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
  have each (b : Vec S n) : (Z.filter (fun x ↦ key x = b)).card ≤ 3*p.absNorm^(e-k) := by
    obtain ⟨g, upper, coeff, value⟩ := sectionCubic_parallelLine hom u (line b)
    have ne : eval u Q ≠ 0 := fun h ↦ leading (h ▸ (p^(a+1)).zero_mem)
    have deg : g.natDegree = 3 := upper.antisymm (Polynomial.le_natDegree_of_ne_zero (coeff ▸ ne))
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
    _ ≤ ∑ _b : Vec S n, 3*p.absNorm^(e-k) := Finset.sum_le_sum (fun b _ ↦ each b)
    _ = _ := by simp [card]

private theorem cubeResidue_budget {z q n a e k : ℕ} (hq : 0 < q)
    (count : z ≤ (q^e)^n * (3*q^(e-k))) (he : k ≤ e) (saved : e ≤ a+3*k) :
    z^3 * q^e ≤ 27 * q^a * ((q^e)^(n+1))^3 := by
  calc
    _ ≤ ((q^e)^n * (3*q^(e-k)))^3 * q^e := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left count 3)
    _ = 27 * ((q^e)^n)^3 * q^((e-k)*3+e) := by rw [pow_add, pow_mul]; ring
    _ ≤ 27 * ((q^e)^n)^3 * q^(e*3+a) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (by omega))
    _ = _ := by rw [pow_add, pow_mul, pow_succ (q^e) n]; ring

/-- Cubing the one-column count removes the ceiling in the local depth.
The loss at bad primes is exactly one factor of the grid-content norm
when the local bounds are multiplied. -/
theorem sectionCubic_primePowerDensity {K : Type} [Field K] [NumberField K] {n : ℕ}
    (Q : Poly (𝓞 K) (n+1)) (hom : Q.IsHomogeneous 3) (nz : sectionGridContent Q ≠ ⊥)
    (p : Ideal (𝓞 K)) [p.IsPrime] (np : p ≠ ⊥) (e : ℕ) :
    (sectionResidueZeros Q (p^e)).ncard^3 * (p^e).absNorm ≤
      27 * p.absNorm^((normalizedFactors (sectionGridContent Q)).count p) *
        ((p^e).absNorm^(n+1))^3 := by
  classical
  let a := (normalizedFactors (sectionGridContent Q)).count p
  have pos := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp np)
  simp only [map_pow]
  by_cases deep : a < e
  · let k := (e-a+2)/3
    obtain ⟨u, leading⟩ := sectionGridContent_direction Q nz p np
    have hk : 0 < k := by dsimp only [k]; omega
    have he : k ≤ e := by dsimp only [k]; omega
    have bound := sectionCubic_primePowerResidues Q hom p np (affineChartGridPoint _ u)
      (Fin.snoc_last ..) leading hk he (show a+3*(k-1) < e by dsimp only [k]; omega)
    exact cubeResidue_budget pos bound he (show e ≤ a+3*k by dsimp only [k]; omega)
  · let := Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero e np)
    have raw := Set.ncard_le_ncard (Set.subset_univ (sectionResidueZeros Q (p^e)))
    rw [Set.ncard_univ, Nat.card_fun, Nat.card_fin, ← Ideal.absNorm_eq_natCard, map_pow] at raw
    apply cubeResidue_budget (k := 0) pos _ (Nat.zero_le _) (by omega : e ≤ a+3*0)
    rw [Nat.sub_zero]
    exact raw.trans (by rw [pow_succ]; gcongr; omega)

end DimensionGrowth
