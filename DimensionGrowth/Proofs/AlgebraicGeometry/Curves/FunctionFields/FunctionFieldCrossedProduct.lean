/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Algebra.Central.Basic
public import Mathlib.RingTheory.Invariant.Defs

/-! The finite crossed product attached to a multiplicative Galois cocycle.
These are the construction and central simplicity argument of TauCeti,
Algebra/CrossedProduct/{Basic,CentralSimple}, commit 76161b5b, adapted to the
project's mathlib. Only the crossed product and its multiplication table are
needed for extracting a coboundary from a split module. -/

public section

open groupCohomology

universe u v w

namespace DimensionGrowth.FunctionFieldTsen

variable (K : Type u) [Field K] (L : Type v) [Field L] [Algebra K L]

@[ext]
structure TwoCocycle where
    toFun : (L ≃ₐ[K] L) → (L ≃ₐ[K] L) → Lˣ
    isMulCocycle₂ : IsMulCocycle₂ fun p ↦ toFun p.1 p.2

variable {K L}

namespace TwoCocycle

variable (c : TwoCocycle K L)

theorem map_toFun_mul_toFun (σ τ ρ : L ≃ₐ[K] L) :
    σ (c.toFun τ ρ : L) * c.toFun σ (τ * ρ) = c.toFun σ τ * c.toFun (σ * τ) ρ := by
  have h := congrArg ((↑) : Lˣ → L) (c.isMulCocycle₂ σ τ ρ)
  simp only [Units.val_mul, AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass] at h
  rw [← h, mul_comm]

@[simp]
theorem toFun_one_left (σ : L ≃ₐ[K] L) : c.toFun 1 σ = c.toFun 1 1 :=
  map_one_fst_of_isMulCocycle₂ c.isMulCocycle₂ σ

theorem toFun_one_right (σ : L ≃ₐ[K] L) : (c.toFun σ 1 : L) = σ (c.toFun 1 1 : L) := by
  simp [map_one_snd_of_isMulCocycle₂ c.isMulCocycle₂ σ]

end TwoCocycle

@[ext]
structure CrossedProduct (c : TwoCocycle K L) : Type v where
    ofFinsupp ::
    toFinsupp : (L ≃ₐ[K] L) →₀ L

namespace CrossedProduct

variable (c : TwoCocycle K L)

noncomputable instance : AddCommGroup (CrossedProduct c) :=
  Equiv.addCommGroup ⟨toFinsupp, ofFinsupp, fun _ ↦ rfl, fun _ ↦ rfl⟩

def equivFinsupp : CrossedProduct c ≃+ ((L ≃ₐ[K] L) →₀ L) where
  toFun := toFinsupp
  invFun := ofFinsupp
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

noncomputable instance : Module L (CrossedProduct c) :=
  (equivFinsupp c).module L

noncomputable instance : Module K (CrossedProduct c) :=
  (equivFinsupp c).module K

instance : IsScalarTower K L (CrossedProduct c) where
  smul_assoc r x a := (equivFinsupp c).injective (smul_assoc r x a.toFinsupp)

noncomputable def basis : Module.Basis (L ≃ₐ[K] L) L (CrossedProduct c) :=
  .ofRepr ((equivFinsupp c).linearEquiv L)

/-- Multiply monomials by twisting the second scalar and the product basis vector. -/
noncomputable instance : Mul (CrossedProduct c) where
  mul a b := ((basis c).repr a).sum fun σ x => ((basis c).repr b).sum fun τ y =>
    (x * σ y * c.toFun σ τ) • basis c (σ * τ)

noncomputable instance : One (CrossedProduct c) where
  one := ((c.toFun 1 1)⁻¹ : Lˣ) • basis c 1

variable {c}

theorem mul_def (a b : CrossedProduct c) :
    a * b = ((basis c).repr a).sum fun σ x => ((basis c).repr b).sum fun τ y =>
      (x * σ y * c.toFun σ τ) • basis c (σ * τ) :=
  (rfl)

variable (c) in
theorem one_def : (1 : CrossedProduct c) = (((c.toFun 1 1)⁻¹ : Lˣ) : L) • basis c 1 :=
  (rfl)

@[simp]
theorem smul_basis_mul_smul_basis (σ τ : L ≃ₐ[K] L) (x y : L) :
    (x • basis c σ) * (y • basis c τ) = (x * σ y * c.toFun σ τ) • basis c (σ * τ) := by
  simp [mul_def, Finsupp.smul_single]

@[elab_as_elim]
theorem induction_on {motive : CrossedProduct c → Prop} (a : CrossedProduct c) (zero : motive 0)
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (smul_basis : ∀ (σ : L ≃ₐ[K] L) (x : L), motive (x • basis c σ)) : motive a := by
  rw [← (basis c).repr.symm_apply_apply a]
  induction (basis c).repr a using Finsupp.induction_linear with
  | zero => simpa using zero
  | add f g hf hg => simpa using add _ _ hf hg
  | single σ x => simpa using smul_basis σ x

noncomputable instance : NonUnitalNonAssocRing (CrossedProduct c) where
  zero_mul a := by simp [mul_def]
  mul_zero a := by simp [mul_def]
  left_distrib a b d := by
    simp only [mul_def, map_add, ← Finsupp.sum_add]
    refine Finsupp.sum_congr fun σ _ => Finsupp.sum_add_index' (fun _ => by simp) fun τ x y => ?_
    simp only [map_add, mul_add, add_mul, add_smul]
  right_distrib a b d := by
    simp only [mul_def, map_add]
    refine Finsupp.sum_add_index' (fun _ => by simp) fun σ x y => ?_
    simp only [add_mul, add_smul, Finsupp.sum_add]

noncomputable instance : NonUnitalRing (CrossedProduct c) where
  mul_assoc a b d := by
    induction a using induction_on with
    | zero => simp only [zero_mul]
    | add a a' ha ha' => simp only [add_mul, ha, ha']
    | smul_basis σ x =>
    induction b using induction_on with
    | zero => simp only [zero_mul, mul_zero]
    | add b b' hb hb' => simp only [add_mul, mul_add, hb, hb']
    | smul_basis τ y =>
    induction d using induction_on with
    | zero => simp only [mul_zero]
    | add d d' hd hd' => simp only [mul_add, hd, hd']
    | smul_basis ρ z =>
    -- both sides are multiples of `u_{στρ}`; their coefficients agree by the cocycle identity
    simp only [smul_basis_mul_smul_basis, map_mul, AlgEquiv.mul_apply, mul_assoc]
    congr 1
    linear_combination (-(x * σ y * σ (τ z))) * c.map_toFun_mul_toFun σ τ ρ

noncomputable instance : NonAssocRing (CrossedProduct c) where
  one_mul a := by
    induction a using induction_on with
    | zero => simp only [mul_zero]
    | add a b ha hb => simp only [mul_add, ha, hb]
    | smul_basis σ x =>
      simp only [one_def, smul_basis_mul_smul_basis, c.toFun_one_left, AlgEquiv.one_apply,
        one_mul]
      rw [mul_right_comm, Units.inv_mul, one_mul]
  mul_one a := by
    induction a using induction_on with
    | zero => simp only [zero_mul]
    | add a b ha hb => simp only [add_mul, ha, hb]
    | smul_basis σ x =>
      rw [one_def, smul_basis_mul_smul_basis, c.toFun_one_right]
      congr 1
      rw [mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one]

noncomputable instance : Ring (CrossedProduct c) where
  __ := (inferInstance : NonUnitalRing (CrossedProduct c))
  __ := (inferInstance : NonAssocRing (CrossedProduct c))

instance : IsScalarTower L (CrossedProduct c) (CrossedProduct c) where
  smul_assoc x a b := by
    simp only [smul_eq_mul]
    induction a using induction_on with
    | zero => simp
    | add a a' ha ha' => simp only [smul_add, add_mul, ha, ha']
    | smul_basis σ y =>
    induction b using induction_on with
    | zero => simp
    | add b b' hb hb' => simp only [mul_add, smul_add, hb, hb']
    | smul_basis τ z => simp only [smul_smul, smul_basis_mul_smul_basis, mul_assoc]

instance : SMulCommClass K (CrossedProduct c) (CrossedProduct c) where
  smul_comm r a b := by
    simp only [smul_eq_mul]
    induction a using induction_on with
    | zero => simp
    | add a a' ha ha' => simp only [add_mul, smul_add, ha, ha']
    | smul_basis σ y =>
    induction b using induction_on with
    | zero => simp
    | add b b' hb hb' => simp only [mul_add, smul_add, hb, hb']
    | smul_basis τ z =>
      simp only [← algebraMap_smul (A := L) r, smul_smul, smul_basis_mul_smul_basis, map_mul,
        AlgEquiv.commutes]
      ring_nf

noncomputable instance : Algebra K (CrossedProduct c) :=
  Algebra.ofModule
    (fun r a b => by rw [← algebraMap_smul L r a, smul_mul_assoc, algebraMap_smul])
    fun r a b => mul_smul_comm r a b

variable (c) in
noncomputable def inc : L →ₐ[K] CrossedProduct c where
  toFun x := (x * (((c.toFun 1 1)⁻¹ : Lˣ) : L)) • basis c 1
  map_one' := by rw [one_mul, one_def]
  map_mul' x y := by
    rw [smul_basis_mul_smul_basis, AlgEquiv.one_apply, mul_one]
    congr 1
    linear_combination (-(x * y * (((c.toFun 1 1)⁻¹ : Lˣ) : L))) * Units.inv_mul (c.toFun 1 1)
  map_zero' := by simp
  map_add' x y := by simp [add_mul, add_smul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one (A := CrossedProduct c), one_def, ← smul_assoc,
      Algebra.smul_def]

theorem inc_apply (x : L) : inc c x = (x * (((c.toFun 1 1)⁻¹ : Lˣ) : L)) • basis c 1 :=
  (rfl)

theorem smul_def (x : L) (a : CrossedProduct c) : x • a = inc c x * a := by
  rw [inc_apply, smul_mul_assoc]
  induction a using induction_on with
  | zero => simp
  | add a b ha hb => simp only [mul_add, smul_add, ha, hb]
  | smul_basis σ y =>
    rw [← one_smul L (basis c 1), smul_basis_mul_smul_basis]
    simp only [c.toFun_one_left, AlgEquiv.one_apply, one_mul, smul_smul]
    congr 1
    linear_combination (-(x * y)) * Units.inv_mul (c.toFun 1 1)

theorem basis_one : basis c 1 = inc c (c.toFun 1 1) := by
  rw [inc_apply, Units.mul_inv, one_smul]

@[simp]
theorem basis_mul_inc (σ : L ≃ₐ[K] L) (x : L) :
    basis c σ * inc c x = inc c (σ x) * basis c σ := by
  rw [← smul_def, inc_apply, ← one_smul L (basis c σ), smul_basis_mul_smul_basis, one_smul,
    c.toFun_one_right, one_mul, ← map_mul, Units.inv_mul_cancel_right, mul_one]

@[simp]
theorem basis_mul_basis (σ τ : L ≃ₐ[K] L) :
    basis c σ * basis c τ = inc c (c.toFun σ τ) * basis c (σ * τ) := by
  rw [← smul_def, ← one_smul L (basis c σ), ← one_smul L (basis c τ),
    smul_basis_mul_smul_basis]
  simp only [map_one, one_mul]

@[simp]
theorem repr_mul_inc (a : CrossedProduct c) (x : L) (σ : L ≃ₐ[K] L) :
    (basis c).repr (a * inc c x) σ = (basis c).repr a σ * σ x := by
  induction a using induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_mul, map_add, Finsupp.add_apply, ha, hb]
  | smul_basis τ y =>
    rw [smul_mul_assoc, basis_mul_inc, ← smul_def, smul_smul]
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
    by_cases h : τ = σ
    · subst h
      ring
    · simp [h]

instance : Nontrivial (CrossedProduct c) :=
  nontrivial_of_ne _ _ ((basis c).ne_zero 1)

instance : Module.Free L (CrossedProduct c) :=
  .of_basis (basis c)

instance [Finite (L ≃ₐ[K] L)] : Module.Finite L (CrossedProduct c) :=
  .of_basis (basis c)

variable (c) in
theorem finrank_eq_finrank_mul_card :
    Module.finrank K (CrossedProduct c) = Module.finrank K L * Nat.card (L ≃ₐ[K] L) := by
  rw [← Module.finrank_mul_finrank K L, Module.finrank_eq_nat_card_basis (basis c)]

instance [Module.Finite K L] [Finite (L ≃ₐ[K] L)] : Module.Finite K (CrossedProduct c) :=
  .trans L (CrossedProduct c)

section Field

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] (c : TwoCocycle K L)

theorem finrank_eq_finrank_sq [IsGalois K L] :
    Module.finrank K (CrossedProduct c) = Module.finrank K L ^ 2 := by
  rw [finrank_eq_finrank_mul_card]
  by_cases h : FiniteDimensional K L
  · rw [IsGalois.card_aut_eq_finrank, sq]
  · simp [Module.finrank_of_not_finite h]

end Field

end CrossedProduct

end DimensionGrowth.FunctionFieldTsen
namespace DimensionGrowth.FunctionFieldTsen

namespace CrossedProduct

section Domain

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  {c : TwoCocycle K L}

private theorem exists_smul_basis_mem (I : TwoSidedIdeal (CrossedProduct c)) (n : ℕ) :
    ∀ a ∈ I, a ≠ 0 → ((basis c).repr a).support.card ≤ n →
      ∃ (σ : L ≃ₐ[K] L) (y : L), y ≠ 0 ∧ y • basis c σ ∈ I := by
  induction n with
  | zero =>
    intro a _ ha hcard
    simp_all
  | succ n ih =>
    classical
    intro a haI ha hcard
    have hpos : 0 < ((basis c).repr a).support.card := by simp_all
    rcases (Nat.succ_le_of_lt hpos).eq_or_lt with h1 | h1
    · -- a single term
      obtain ⟨σ, y, hy, hσ⟩ := Finsupp.card_support_eq_one'.1 h1.symm
      refine ⟨σ, y, hy, ?_⟩
      rwa [← (basis c).repr_symm_single, ← hσ, LinearEquiv.symm_apply_apply]
    · -- two distinct automorphisms `σ ≠ ρ` in the support, separated by some `x`
      obtain ⟨σ, hσ, ρ, hρ, hne⟩ := Finset.one_lt_card.1 h1
      obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hne
      have hb : ∀ τ, (basis c).repr (a * inc c x - inc c (ρ x) * a) τ =
          (basis c).repr a τ * (τ x - ρ x) := fun τ => by
        rw [← smul_def, map_sub, Finsupp.sub_apply, repr_mul_inc, map_smul, Finsupp.smul_apply,
          smul_eq_mul]
        ring
      refine ih (a * inc c x - inc c (ρ x) * a)
        (I.sub_mem (I.mul_mem_right _ _ haI) (I.mul_mem_left _ _ haI)) ?_ ?_
      · intro h0
        have := hb σ
        rw [h0, map_zero, Finsupp.zero_apply] at this
        exact mul_ne_zero (Finsupp.mem_support_iff.1 hσ) (sub_ne_zero.2 hx) this.symm
      · have hsub : ((basis c).repr (a * inc c x - inc c (ρ x) * a)).support ⊆
            ((basis c).repr a).support.erase ρ := fun τ hτ => by
          rw [Finsupp.mem_support_iff, hb] at hτ
          refine Finset.mem_erase.2 ⟨?_, Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hτ)⟩
          rintro rfl
          simp at hτ
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hρ] at this
        omega

theorem exists_ne_zero_and_inc_mem (c : TwoCocycle K L)
    {I : TwoSidedIdeal (CrossedProduct c)} (hI : I ≠ ⊥) :
    ∃ y : L, y ≠ 0 ∧ inc c y ∈ I := by
  obtain ⟨a, haI, ha : a ≠ 0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.2 hI)
  obtain ⟨σ, y, hy, hmem⟩ := exists_smul_basis_mem I _ a haI ha le_rfl
  refine ⟨y * c.toFun σ σ⁻¹ * c.toFun 1 1, ?_, ?_⟩
  · exact fun h ↦ hy ((c.toFun σ σ⁻¹).mul_left_eq_zero.mp
      ((c.toFun 1 1).mul_left_eq_zero.mp h))
  · simpa only [smul_def, mul_assoc, basis_mul_basis, mul_inv_cancel, basis_one, ← map_mul]
      using I.mul_mem_right _ (basis c σ⁻¹) hmem

end Domain

section Simple

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  {c : TwoCocycle K L}

instance instIsSimpleRing : IsSimpleRing (CrossedProduct c) :=
  .of_eq_bot_or_eq_top fun I => or_iff_not_imp_left.2 fun hI => by
    obtain ⟨y, hy, hmem⟩ := exists_ne_zero_and_inc_mem c hI
    apply I.one_mem_iff.1
    simpa [← map_mul, hy] using I.mul_mem_left (inc c y⁻¹) _ hmem

end Simple

section Central

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  (c : TwoCocycle K L)

instance instIsCentral [Algebra.IsInvariant K L (L ≃ₐ[K] L)] :
    Algebra.IsCentral K (CrossedProduct c) where
  out a ha := by
    rw [Subalgebra.mem_center_iff] at ha
    -- commuting with `L` kills the coefficients off `u_1`
    have h1 : ∀ σ ≠ 1, (basis c).repr a σ = 0 := fun σ hσ => by
      obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hσ
      rw [AlgEquiv.one_apply] at hx
      have h := congrArg (fun b => (basis c).repr b σ) (ha (inc c x))
      simp only [← smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul, repr_mul_inc] at h
      exact (mul_eq_zero.1 (by linear_combination h)).resolve_right (sub_ne_zero.2 hx.symm)
    -- so `a = y · c(1, 1)⁻¹ · u_1 = inc c y` for `y = a_1 · c(1, 1)`
    set y := (basis c).repr a 1 * c.toFun 1 1
    have ha1 : a = inc c y := by
      apply (basis c).repr.injective
      ext σ
      rw [inc_apply, mul_assoc, Units.mul_inv, mul_one, map_smul, Module.Basis.repr_self,
        Finsupp.smul_apply, smul_eq_mul]
      by_cases hσ : σ = 1
      · simp [hσ]
      · simp [h1 σ hσ, Ne.symm hσ]
    -- commuting with `u_τ` makes `y` fixed by `τ`
    have hfix : ∀ τ : L ≃ₐ[K] L, τ • y = y := fun τ => by
      rw [AlgEquiv.smul_def]
      have h := ha (basis c τ)
      rw [ha1, basis_mul_inc, ← smul_def, ← smul_def] at h
      simpa only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.single_eq_same, mul_one] using congrArg (fun b => (basis c).repr b τ) h
    obtain ⟨r, hr⟩ := Algebra.IsInvariant.isInvariant (A := K) y hfix
    rw [ha1, ← hr, AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r

end Central

end CrossedProduct

end DimensionGrowth.FunctionFieldTsen
