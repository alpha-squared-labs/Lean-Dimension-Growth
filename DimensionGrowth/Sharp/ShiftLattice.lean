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
public import DimensionGrowth.Sharp.ShiftRounding
public import DimensionGrowth.Sharp.NearCentres
public import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.IntegralPlaneReduction
import Mathlib.Tactic

/-! Exact endpoint. Adapted from ShiftPrimeAveraging. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpCongruence

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def emb (x : Vec (𝓞 K) n) : Vec K n := fun i ↦ x i

omit [NumberField K] in
theorem emb_inj : Function.Injective (emb (K:=K) (n:=n)) :=
  fun _ _ h ↦ funext fun i ↦ RingOfIntegers.coe_injective (congrFun h i)

omit [NumberField K] in
@[simp] theorem emb_sub (x y : Vec (𝓞 K) n) : emb (x-y) = emb x - emb y := by
  ext i
  simp [emb]

def hits (D : Submodule K (Vec K n)) (I J : Ideal (𝓞 K)) : Submodule (𝓞 K) (Vec (𝓞 K) n) where
  carrier := {h | (∀ i, h i ∈ I) ∧ inReduction D J h}
  zero_mem' := by
    refine ⟨fun _ ↦ I.zero_mem,0,by simp; exact D.zero_mem,?_⟩ <;> simp
  add_mem' := by
    rintro x y ⟨xi,u,hu,ex⟩ ⟨yi,v,hv,ey⟩
    refine ⟨fun i ↦ I.add_mem (xi i) (yi i),u+v,?_,fun i ↦ ?_⟩
    · simpa [Pi.add_def] using D.add_mem hu hv
    · simpa only [Pi.add_apply,add_sub_add_comm] using J.add_mem (ex i) (ey i)
  smul_mem' := by
    rintro a x ⟨xi,u,hu,ex⟩
    refine ⟨fun i ↦ I.mul_mem_left _ (xi i),a • u,?_,fun i ↦ ?_⟩
    · simpa only [Pi.smul_def,smul_eq_mul,RingOfIntegers.coe_eq_algebraMap,map_mul] using D.smul_mem (a:K) hu
    · simpa [mul_sub] using J.mul_mem_left a (ex i)

def layer (V : Submodule (𝓞 K) (Vec (𝓞 K) n)) (B : ℝ) :=
  {x ∈ V | emb x ∈ integralBox K n B}

theorem layer_iff {D : Submodule K (Vec K n)} {I J : Ideal (𝓞 K)} {B : ℝ} {h : Vec (𝓞 K) n} :
    h ∈ layer (hits D I J) B ↔ h ∈ shiftPool (K:=K) n I B ∧ inReduction D J h :=
  ⟨fun h ↦ ⟨⟨h.1.1,h.2⟩,h.1.2⟩, fun h ↦ ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

open SharpNear

theorem proper (V : Submodule (𝓞 K) (Vec (𝓞 K) n)) {B R a : ℝ} (hr : 0 < R) (le : R ≤ B)
    (fin : (layer V B).Finite)
    (rk : Submodule.span K (emb '' layer V B) ≠ ⊤)
    (small : CardBound (layer V R) a) :
    CardBound (layer V B) (packConst K n * (B/R)^(n-1) * a) := by
  classical
  let S := layer V B
  let U := Submodule.span K (emb '' S)
  have rank : finrank K U ≤ n-1 := by
    have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (show U ≠ ⊤ from rk))
    simp [Vec] at lt ⊢
    omega
  have dir (x) (hx : x ∈ emb '' S) : x ∈ U := Submodule.subset_span hx
  obtain ⟨T,sub,sep,cover⟩ := centres U (emb '' S) R (fin.image _)
  have box : T ⊆ integralBox K n B := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := sub hz
    exact hx.2
  have diff (x) (hx : x ∈ T) (y) (hy : y ∈ T) : x-y ∈ U :=
    U.sub_mem (dir _ (sub hx)) (dir _ (sub hy))
  have c := packing U hr le box diff fun x hx y hy ↦ sep x hx y hy (diff x hx y hy)
  have cost := c.weaken (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ((one_le_div hr).mpr le) rank) (packPos K n).le)
  let fibre (t : T) := {x ∈ S | emb x - t.val ∈ integralBox K n R}
  apply cardBound_of_set_cover cost S fibre _ ((Nat.cast_nonneg _).trans small.2)
  · intro t
    obtain ⟨y,hy,eq⟩ := sub t.property
    have maps : Set.MapsTo (fun x ↦ x-y) (fibre t) (layer V R) := by
      intro x hx
      refine ⟨V.sub_mem hx.1.1 hy.1,?_⟩
      rw [emb_sub,eq]; exact hx.2
    have inj : Set.InjOn (fun x ↦ x-y) (fibre t) := fun _ _ _ _ h ↦ sub_left_inj.mp h
    exact ⟨Set.Finite.of_injOn maps inj small.1,
      (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn _ maps inj small.1)).trans small.2⟩
  · intro x hx
    by_cases h : emb x ∈ T
    · refine ⟨⟨_,h⟩,hx,?_⟩
      have d : 0 < finrank ℚ K := finrank_pos
      simp [integralBox,d.ne',hr.le,isIntegral_zero]
    obtain ⟨y,hy,_,close⟩ := cover _ ⟨x,hx,rfl⟩ h
    exact ⟨⟨_,hy⟩,hx,close⟩

end DimensionGrowth.SharpCongruence
