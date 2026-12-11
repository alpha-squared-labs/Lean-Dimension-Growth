/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.Polynomials.FactorSpecialization
public import DimensionGrowth.Proofs.Algebra.Polynomials.PowerSubstitution
import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.SpecializationArchimedean
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A simultaneous integral translation at all infinite places. Kronecker
substitution is applied only to the fixed degree e, independently of t. -/

public noncomputable section
open MvPolynomial NumberField
open scoped BigOperators Classical
namespace DimensionGrowth

private theorem scaled_affine_eval {k : Type} [Field k] {n e : ℕ} (g : Poly k n)
    (deg : g.totalDegree ≤ e) (a : k) (z : Vec k n) :
    eval z (affineFromCoefficients (fun d : AffineTerms n e ↦ g.coeff d.val*a^d.val.degree)) =
      eval (fun i ↦ a*z i) g := by
  conv_rhs => rw [← affineFromCoefficients_recover g deg]
  simp only [affineFromCoefficients,map_sum,eval_monomial]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finsupp.prod_fintype d.val _ (fun _ ↦ pow_zero _),Finsupp.prod_fintype d.val _ (fun _ ↦ pow_zero _)]
  simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← Finsupp.degree_eq_sum]
  ring

/-- For relative radius R at an infinite place, the same integral centre
simultaneously detects every weighted coefficient of the original polynomial.
The constants precede the polynomial and the radius. -/
theorem weightedCoefficients_archimedeanCentre (K : Type) [Field K] [NumberField K] (n e : ℕ) :
    ∃ H C : ℝ, 1 ≤ H ∧ 1 ≤ C ∧ ∀ (g : Poly (Integers K) n) (R : ℝ),
      g.totalDegree ≤ e → 1 ≤ R → ∃ y : Vec (Integers K) n,
        (∀ i (v : InfinitePlace K), v (y i:K) ≤ H*R) ∧
        ∀ d ∈ g.support, ∀ v : InfinitePlace K,
          v (g.coeff d:K)*R^d.degree ≤ C*v (eval y g:K) := by
  let b := e+1
  let D := e*b^n
  let m := Fintype.card (InfinitePlace K)*D+1
  let T := (Finset.range m).map (Nat.castEmbedding (R := ℤ))
  obtain ⟨C,hC,pick⟩ := integerNodes_archimedean K T D
  let H := 1+∑ s ∈ T, ∑ i : Fin n, (s.natAbs:ℝ)^(b^i.val)
  have hH : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  refine ⟨2*H,C,by linarith,hC,?_⟩
  intro g R dg hR
  let φ := algebraMap (Integers K) K
  let f := MvPolynomial.map φ g
  let L := ⌈R⌉₊
  have RL : R ≤ L := Nat.le_ceil R
  have L2 : (L:ℝ) ≤ 2*R := (Nat.ceil_lt_add_one (zero_le_one.trans hR)).le.trans (by linarith)
  have df : f.totalDegree ≤ e := (Finset.sup_mono (support_map_subset φ g)).trans dg
  let fL := affineFromCoefficients (fun d : AffineTerms n e ↦ f.coeff d.val*(L:K)^d.val.degree)
  have dL : fL.totalDegree ≤ e := degree_affineFromCoefficients _
  let G := powerSubstitution b fL
  have dG : G.natDegree ≤ D := (powerSubstitution_degree (by dsimp [b]; omega) fL).trans
    (Nat.mul_le_mul_right _ dL)
  obtain ⟨S,sub,count,atNode⟩ := pick 1 (fun _ ↦ G) (fun _ ↦ dG)
  have many : T.card = m := by simp [T]
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0 < S.card by dsimp [m] at many; omega)
  let z : Vec K n := fun i ↦ (s:K)^(b^i.val)
  let y : Vec (Integers K) n := fun i ↦ L * (s:Integers K)^(b^i.val)
  have evalG : G.eval (s:K) = φ (eval y g) := by
    rw [show G.eval (s:K) = eval z fL from powerSubstitution_eval _ _,scaled_affine_eval f df, map_eval]
    congr 1
  refine ⟨y,?_,?_⟩
  · intro i v
    have term := (Finset.single_le_sum (s := Finset.univ)
      (f := fun j : Fin n ↦ (s.natAbs:ℝ)^(b^j.val)) (fun _ _ ↦ by positivity) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun p : ℤ ↦ ∑ j : Fin n, (p.natAbs:ℝ)^(b^j.val)) (fun _ _ ↦ by positivity) (sub hs))
    change v (φ (L * (s:Integers K)^(b^i.val))) ≤ _
    rw [map_mul,map_pow,map_natCast,map_intCast,map_mul,map_pow,v.map_natCast,v.map_intCast,Int.norm_eq_abs,
      ← Int.cast_abs,← Nat.cast_natAbs]
    exact (mul_le_mul L2 (term.trans (le_add_of_nonneg_left zero_le_one)) (by positivity) (by linarith)).trans_eq (by ring)
  · intro d hd v
    have mem : d ∈ jetExponents n (e+1) := mem_jetExponents.mpr (Nat.lt_succ_of_le ((le_totalDegree hd).trans dg))
    let i : AffineTerms n e := ⟨d,mem⟩
    have cL : fL.coeff d = φ (g.coeff d)*(L:K)^d.degree := (coeff_affineFromCoefficients _ i).trans (by rw [coeff_map])
    have non : φ (g.coeff d) ≠ 0 := (map_ne_zero_iff φ RingOfIntegers.coe_injective).mpr (mem_support_iff.mp hd)
    have nL : (L:K) ≠ 0 := Nat.cast_ne_zero.mpr (by
      have := hR.trans RL; exact Nat.one_le_iff_ne_zero.mp (by exact_mod_cast this))
    have inL := mem_support_iff.mpr (cL ▸ mul_ne_zero non (pow_ne_zero _ nL))
    have num := powerSubstitution_coeff fL (show fL.totalDegree < b from Nat.lt_succ_of_le dL) inL
    let w := powerIndex b d
    have index : w ≤ D := (powerIndex_le_of_mem_support (b := b) (by dsimp [b]; omega) fL inL).trans
      (Nat.mul_le_mul_right _ dL)
    have coeffBound : v (G.coeff w) ≤ polynomialCoeffMax v (fun _ : Fin 1 ↦ G) D :=
      Finite.le_ciSup (fun j : Fin 1 × Fin (D+1) ↦ v (G.coeff j.2)) (0,⟨w,by omega⟩)
    have value : polynomialValueMax v (fun _ : Fin 1 ↦ G) s = v (φ (eval y g)) := by simp [polynomialValueMax,evalG]
    have bound := coeffBound.trans (atNode s hs v)
    rw [value,show G.coeff w = fL.coeff d from num,cL,map_mul,map_pow,v.map_natCast] at bound
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hR) RL _) (apply_nonneg v _)).trans bound

end DimensionGrowth
