/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzPencilFlat
public import Mathlib.RingTheory.GradedAlgebra.Basic
import TauCeti.LinearAlgebra.Exact

/-! Katz, Lemma 9. A regular base section (L,H) on a graded
coordinate ring makes every pencil member a nonzerodivisor. Its
multiplication sequence computes the same Hilbert function in all
degrees at least d. The argument allows a nonintegral coordinate ring. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial
open scoped Polynomial
namespace DimensionGrowth.Katz

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

/-- A degree-one element cannot divide a nonzero element to all powers. -/
theorem graded_separated_at_linear {L x : A} (lin : L ∈ 𝒜 1) (divides : ∀ m : ℕ, L^m ∣ x) : x = 0 := by
  apply (DirectSum.decompose 𝒜).injective
  rw [DirectSum.decompose_zero]
  ext n
  obtain ⟨y,eq⟩ := divides (n+1)
  have deg : L^(n+1) ∈ 𝒜 (n+1) := by simpa using SetLike.pow_mem_graded (n+1) lin
  exact eq ▸ DirectSum.coe_decompose_mul_of_left_mem_of_not_le 𝒜 deg (b := y) (by omega : ¬n+1 ≤ n)

/-- The regular pair on the fixed base section suffices on every
member, also on a Cohen–Macaulay cone with several components. -/
theorem pencilMember_regular_of_regular_pair {H L : A} (lin : L ∈ 𝒜 1) (regL : L ∈ nonZeroDivisors A)
    (regH : Ideal.Quotient.mk (Ideal.span {L}) H ∈ nonZeroDivisors _) (u : A) :
    H - u * L ∈ nonZeroDivisors A := by
  let I := Ideal.span {L}
  let π := Ideal.Quotient.mk I
  have zeroL : π L = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have reduce {x : A} (hx : x * (H-u*L) = 0) : L ∣ x := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply regH.2
    simpa only [map_mul,map_sub,zeroL,mul_zero,sub_zero,map_zero] using congrArg π hx
  apply mem_nonZeroDivisors_iff_right.mpr
  intro x hx
  apply graded_separated_at_linear 𝒜 lin
  intro m
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    obtain ⟨y,rfl⟩ := reduce hx
    have hy : y * (H-u*L) = 0 := regL.1 _ (by rwa [←mul_assoc])
    obtain ⟨z,rfl⟩ := ih y hy
    exact ⟨z,by ring⟩

variable {d : ℕ} {H D : A}

/-- In degree d+n, the quotient by H−tD has dimension
dim A_(d+n) − dim A_n. This holds for each t with the same
right-hand side and hence gives the constant Hilbert polynomial. -/
theorem pencilMember_hilbert (hH : H ∈ 𝒜 d) (hD : D ∈ 𝒜 d) (t : k)
    (reg : H-t • D ∈ nonZeroDivisors A) (n : ℕ) [Module.Finite k (𝒜 (d+n))] :
    let m := H-t • D
    Module.finrank k ((𝒜 (d+n)).map (Ideal.Quotient.mkₐ k (Ideal.span {m})).toLinearMap) +
      Module.finrank k (𝒜 n) = Module.finrank k (𝒜 (d+n)) := by
  let m := H - t • D
  have hm : m ∈ 𝒜 d := (𝒜 d).sub_mem hH ((𝒜 d).smul_mem t hD)
  let μ := ((LinearMap.mulLeft k m).domRestrict (𝒜 n)).codRestrict (𝒜 (d+n))
    (fun x ↦ SetLike.mul_mem_graded hm x.property)
  let q := (Ideal.Quotient.mkₐ k (Ideal.span {m})).toLinearMap.submoduleMap (𝒜 (d+n))
  have inj : Function.Injective μ := fun x y eq ↦ Subtype.ext
    ((isRegular_iff_mem_nonZeroDivisors.mpr reg).left (congrArg Subtype.val eq))
  have seq : Function.Exact μ q := by
    intro x
    constructor
    · intro eq
      obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val eq))
      change x.val = m * y at hy
      refine ⟨DirectSum.decompose 𝒜 y n,Subtype.ext ?_⟩
      have h := DirectSum.coe_decompose_mul_of_left_mem_of_le 𝒜 hm (b := y) (Nat.le_add_right d n)
      rw [Nat.add_sub_cancel_left,←hy,DirectSum.decompose_of_mem_same 𝒜 x.property] at h
      exact h.symm
    · rintro ⟨y,rfl⟩
      exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨y.val,rfl⟩))
  simpa only [add_comm] using (seq.finrank_eq_add inj (LinearMap.submoduleMap_surjective _ _)).symm

end DimensionGrowth.Katz
