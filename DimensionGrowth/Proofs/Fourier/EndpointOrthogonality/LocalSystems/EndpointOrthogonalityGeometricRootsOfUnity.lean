/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleModTwoRoots
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Ring.GeomSum

/-! Over a geometric field, prime-to-characteristic roots of unity in an
arbitrary nonzero local algebra are pulled back uniquely from the ground field. -/

@[expose] public noncomputable section
open Polynomial
namespace DimensionGrowth.EndpointOrthogonality
open scoped Classical
variable {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [IsLocalRing A]
  (f : K →+* A) (m : ℕ) (pos : 0 < m) (unit : (m : K) ≠ 0)

include pos unit in
theorem rootInLocalAlgebra (x : A) (root : x^m = 1) : ∃ b : K, b^m = 1 ∧ f b = x := by
  let ρ := IsLocalRing.residue A
  let φ := ρ.comp f
  let P : K[X] := X^m-1
  have monic : P.Monic := monic_X_pow_sub_C (1:K) pos.ne'
  have qnz : P.map φ ≠ 0 := (monic.map φ).ne_zero
  have rx : ρ x ∈ (P.map φ).roots := (mem_roots qnz).mpr (by
    change eval (ρ x) (map φ (X^m-1)) = 0
    simp [←map_pow,root])
  rw [(IsAlgClosed.splits P).roots_map_of_injective φ.injective] at rx
  obtain ⟨b,hb,eb⟩ := Multiset.mem_map.mp rx
  have bp : b^m = 1 := by
    have h := (mem_roots monic.ne_zero).mp hb
    apply sub_eq_zero.mp
    simpa [P, IsRoot.def] using h
  have fb : (f b)^m = 1 := by rw [← map_pow,bp,map_one]
  let t := ∑ i ∈ Finset.range m, x^i * (f b)^(m-1-i)
  have nz : IsUnit t := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by
    change ρ (∑ i ∈ Finset.range m, _) ≠ 0
    simp only [map_sum,map_mul,map_pow]
    change ∑ i ∈ Finset.range m, (ρ x)^i*(φ b)^(m-1-i) ≠ 0
    rw [eb, geom_sum₂_self]
    have mx : (m : IsLocalRing.ResidueField A) ≠ 0 := by
      simpa only [map_natCast] using ((map_ne_zero φ).2 unit)
    have xu : ρ x ≠ 0 := by
      intro z
      have h := congrArg ρ root
      rw [map_pow,z,zero_pow pos.ne',map_one] at h
      exact zero_ne_one h
    exact mul_ne_zero mx (pow_ne_zero _ xu))
  have z : (x-f b)*t = 0 := by
    change (x-f b)*(∑ i ∈ Finset.range m, _) = 0
    rw [(Commute.all x (f b)).mul_geom_sum₂,root,fb,sub_self]
  exact ⟨b,bp,(sub_eq_zero.mp (nz.mul_left_inj.mp (z.trans (zero_mul t).symm))).symm⟩

include pos unit in
/-- The actual restriction homomorphism is bijective on roots of unity. -/
theorem rootsOfUnity_local_bijective : Function.Bijective (restrictRootsOfUnity f m) := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply Units.ext
    exact f.injective (congrArg (fun z : rootsOfUnity m A ↦ (z.val : A)) h)
  · intro x
    obtain ⟨b,pb,eq⟩ := rootInLocalAlgebra f m pos unit (x.val:A) (congrArg Units.val (show x.val^m = 1 from x.property))
    have bn : b ≠ 0 := by rintro rfl; simp [zero_pow pos.ne'] at pb
    refine ⟨⟨Units.mk0 b bn,Units.ext pb⟩,Subtype.ext (Units.ext eq)⟩

end DimensionGrowth.EndpointOrthogonality
