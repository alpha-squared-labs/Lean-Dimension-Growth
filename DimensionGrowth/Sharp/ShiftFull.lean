/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftReductionCertificates
public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.NumberFieldPrimeEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionCongruenceBoxes

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftPrimeAveraging
public import DimensionGrowth.Sharp.ShiftRepresentatives
import Mathlib.Tactic

/-! Exact endpoint. Adapted from ShiftPrimeAveraging. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpCongruence


theorem full (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C > (0:ℝ), ∀ (I J : Ideal (𝓞 K)) [J.IsMaximal] (D : Submodule K (Vec K n))
      (B L Q : ℝ), 0 < B → 1 ≤ L → 0 < Q → I ≠ ⊥ → J ≠ ⊥ →
      B/I.absNorm ≤ L → Q ≤ J.absNorm →
      (∃ x : Vec (𝓞 K) n, (∀ i, x i ∈ I) ∧ ¬inReduction D J x) →
      Submodule.span K (emb '' layer (hits D I J) B) = ⊤ →
      CardBound (layer (hits D I J) B) (C*L^n/Q) := by
  classical
  obtain ⟨M,mo,round⟩ := reps K n
  let d := finrank ℚ K
  let A := (2:ℝ)^d*M
  have ao : 1 ≤ A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) mo
  refine ⟨(3^d:ℝ)^n*A^n,by positivity,?_⟩
  rintro I J inst D B L Q bp lo qp ni nj width norm ⟨x,xi,xout⟩ rank
  let _ := Ideal.Quotient.field J
  let k := 𝓞 K ⧸ J
  let φ := Ideal.Quotient.mk J
  let W := integralPlaneReduction D φ
  let V := hits D I J
  let S := layer V B
  let red (h : Vec (𝓞 K) n) : Vec k n := φ ∘ h
  have test (h) : inReduction D J h ↔ red h ∈ W :=
    inReduction_iff_integralPlaneReduction D φ Ideal.mk_ker h
  have out : red x ∉ W := fun h ↦ xout ((test x).mpr h)
  have sub (y z : Vec (𝓞 K) n) : red (y-z) = red y-red z := by
    ext; simp [red]
  choose a ha using (show ∀ t : k, ∃ a : 𝓞 K, φ a=t from fun _ ↦ Ideal.Quotient.mk_surjective _)
  choose y yh box using fun t ↦ round V B bp rank (a t • x)
  have inside (t) (i) : y t i ∈ I := by
    have own := I.sub_mem (I.mul_mem_left (a t) (xi i)) ((yh t).1 i)
    simpa using own
  have dif (t) : t • red x - red (y t) ∈ W := by
    have h := (test _).mp (yh t).2
    rw [sub,show red (a t • x) = t • red x by ext; simp [red,ha]] at h
    exact h
  let g (p : Vec (𝓞 K) n × k) := p.1 + y p.2
  let T := S ×ˢ (Set.univ : Set k)
  have inj : Set.InjOn g T := by
    rintro ⟨u,t⟩ hu ⟨v,s⟩ hv eq
    change u + y t = v + y s at eq
    have e : y t - y s = v-u := by linear_combination (norm:=abel) eq
    have h : red (y t) - red (y s) ∈ W := by
      rw [←sub,e,sub]
      exact W.sub_mem ((test _).mp hv.1.1.2) ((test _).mp hu.1.1.2)
    have z : (t-s) • red x ∈ W := by
      rw [sub_smul]
      have a₀ := W.add_mem (W.sub_mem (dif t) (dif s)) h
      rw [sub_sub_sub_comm,sub_add_cancel] at a₀
      exact a₀
    have same : t=s := by
      by_contra bad
      exact out ((W.smul_mem_iff (sub_ne_zero.mpr bad)).mp z)
    subst s
    exact Prod.ext (add_right_cancel eq) rfl
  have maps : Set.MapsTo g T (shiftPool (K:=K) n I (A*B)) := by
    rintro ⟨h,t⟩ mem
    have hb : h ∈ S := mem.1
    have cap (j) : integralWidth (emb h j) (M*B) :=
      ⟨hb.2.1 j,fun v ↦ (hb.2.2 j v).trans (le_mul_of_one_le_left bp.le mo)⟩
    refine ⟨fun i ↦ I.add_mem (hb.1.1 i) (inside t i),fun i ↦ (h i+y t i).isIntegral_coe,?_⟩
    intro i v
    have q := (integralWidth_add_same (mul_nonneg (zero_le_one.trans mo) bp.le) (cap i)
      (show integralWidth (emb (y t) i) (M*B) from ⟨(box t).1 i,(box t).2 i⟩)).2 v
    simpa [emb,g,A,mul_assoc,d] using q
  have big := shiftPool_count n ni (mul_nonneg (zero_le_one.trans ao) bp.le)
    (one_le_mul_of_one_le_of_one_le ao lo) (by rw [mul_div_assoc]; gcongr)
  have fin : S.Finite := (shiftPool_count n ni bp.le lo width).1.subset (fun _ h ↦ (layer_iff.mp h).1)
  have h := (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ maps inj big.1)).trans big.2
  rw [show T = S ×ˢ (Set.univ : Set k) from rfl,Set.ncard_prod,Set.ncard_univ,
    show Nat.card k = J.absNorm from (Ideal.absNorm_eq_natCard J).symm,Nat.cast_mul,mul_pow,←mul_assoc] at h
  exact ⟨fin,(le_div_iff₀ qp).mpr ((mul_le_mul_of_nonneg_left norm (Nat.cast_nonneg _)).trans h)⟩

end DimensionGrowth.SharpCongruence
