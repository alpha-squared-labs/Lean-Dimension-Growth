/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzHilbertFibreRank
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import StacksFrontier.RingTheory.HomogeneousLocalization.AwayFlatOverBase

/-! In the Hilbert polynomial flatness criterion over the parameter line, the
finitely many low degrees of a homogeneous coordinate ring do not affect Proj. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory HomogeneousLocalization Polynomial
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Polynomial
section
variable {B S : Type} [CommRing B] [CommRing S] [Algebra B S]
  (𝒜 : ℕ → Submodule B S) [GradedAlgebra 𝒜]

/-- Eventual flatness of the graded components over the base ring gives flatness of each
positive-degree homogeneous localization. -/
theorem chart_flat_of_eventual_flat {d : ℕ} {x : S} (hx : x ∈ 𝒜 d) (hd : 0 < d) (N : ℕ)
    (flat : ∀ j ≥ N, Module.Flat B (𝒜 j)) :
    ((fromZeroRingHom 𝒜 (.powers x)).comp (algebraMap B (𝒜 0))).Flat := by
  let h₀ (r : B) : algebraMap B S r ∈ 𝒜 0 := SetLike.algebraMap_mem_graded 𝒜 r
  exact Away.flat_fromZeroRingHom_comp 𝒜 h₀ x hx N fun n hn ↦
    flat (n * d) (hn.trans (Nat.le_mul_of_pos_right n hd))

/-- Flatness of the actual morphism Proj S → Spec B follows already from
the graded pieces in all sufficiently large degrees. -/
theorem proj_flat_of_eventual_flat (N : ℕ) (flat : ∀ j ≥ N, Module.Flat B (𝒜 j)) :
    Flat (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap B (𝒜 0)))) := by
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @AlgebraicGeometry.Flat.{0}) (Proj.affineOpenCover 𝒜).openCover).mpr ?_
  intro i
  change Flat (Proj.awayι 𝒜 i.2.val i.2.property i.1.property ≫ _ ≫ _)
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  exact Flat.SpecMap_iff.mpr (chart_flat_of_eventual_flat 𝒜 i.2.property i.1.property N flat)

private theorem chart_eq_zero_of_eventual_regular {d : ℕ} {x : S} (hx : x ∈ 𝒜 d) (hd : 0 < d) (N : ℕ)
    (r : B) (reg : ∀ j ≥ N, ∀ b : 𝒜 j, r • b = 0 → b = 0)
    (z : Away 𝒜 x) (hz : r • z = 0) : z = 0 := by
  let e := Away.tailDirectLimitEquiv 𝒜 hx N
  obtain ⟨w, rfl⟩ := e.surjective z
  have hw : r • w = 0 := e.injective (by simpa using hz)
  obtain ⟨i, b, rfl⟩ := Module.DirectLimit.exists_of w
  rw [← LinearMap.map_smul] at hw
  obtain ⟨j, hij, heq⟩ := Module.DirectLimit.of.zero_exact hw
  rw [LinearMap.map_smul] at heq
  have large : N ≤ (N + j) • d := (Nat.le_add_right N j).trans (Nat.le_mul_of_pos_right _ hd)
  have hb := reg _ large _ heq
  rw [← Module.DirectLimit.of_f (hij := hij), hb, map_zero, map_zero]

/-- Over a PID it suffices to compare the Hilbert function at each nonzero prime with
that of the generic fibre in all sufficiently large degrees for that prime. -/
theorem proj_flat_of_pointwise_eventual_fibreRank [IsDomain B] [IsPrincipalIdealRing B]
    (finite : ∀ j, Module.Finite B (𝒜 j))
    (same : ∀ (p : Ideal B) [p.IsPrime], p ≠ ⊥ → ∃ N : ℕ, ∀ j ≥ N,
      Module.finrank p.ResidueField (p.Fiber (𝒜 j)) =
        Module.finrank (⊥ : Ideal B).ResidueField ((⊥ : Ideal B).Fiber (𝒜 j))) :
    Flat (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap B (𝒜 0)))) := by
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @AlgebraicGeometry.Flat.{0}) (Proj.affineOpenCover 𝒜).openCover).mpr ?_
  intro i
  change Flat (Proj.awayι 𝒜 i.2.val i.2.property i.1.property ≫ _ ≫ _)
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  apply Flat.SpecMap_iff.mpr
  change (algebraMap B (Away 𝒜 i.2.val)).Flat
  rw [RingHom.flat_algebraMap_iff, Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, Submodule.eq_bot_iff]
  rintro z ⟨⟨r, hr⟩, hz⟩
  change r • z = 0 at hz
  suffices h : ∀ b : B, b ≠ 0 → ∀ y : Away 𝒜 i.2.val, b • y = 0 → y = 0 from
    h r (nonZeroDivisors.ne_zero hr) z hz
  intro b
  induction b using WfDvdMonoid.induction_on_irreducible with
  | zero => simp
  | unit u hu =>
    intro _ y hy
    exact hu.smul_eq_zero.mp hy
  | mul b a hb ha ih =>
    intro _ y hy
    let p := Ideal.span ({a} : Set B)
    have : p.IsPrime := (Ideal.span_singleton_prime ha.ne_zero).mpr ha.prime
    obtain ⟨N, hN⟩ := same p (by simpa [p] using ha.ne_zero)
    apply ih hb
    rw [mul_smul] at hy
    exact chart_eq_zero_of_eventual_regular 𝒜 i.2.property i.1.property N a (fun j hj b' hh ↦
      letI := finite j
      eq_zero_of_irreducible_smul_of_finrank_eq_generic (𝒜 j) ha p rfl (hN j hj) hh) _ hy

open Polynomial in
/-- If the generic and every evaluated Hilbert function are eventually represented by
one rational polynomial, the projective morphism over the geometric parameter line is flat.
The thresholds may depend on the scalar parameter. -/
theorem proj_flat_of_common_fibrePolynomial {k S : Type} [Field k] [IsAlgClosed k] [CommRing S]
    [Algebra (Polynomial k) S] [Algebra k S] [IsScalarTower k (Polynomial k) S]
    (𝒜 : ℕ → Submodule (Polynomial k) S) [GradedAlgebra 𝒜]
    (finite : ∀ j, Module.Finite (Polynomial k) (𝒜 j)) (P : Polynomial ℚ)
    (generic : ∃ N : ℕ, ∀ j ≥ N, (Module.finrank (⊥ : Ideal (Polynomial k)).ResidueField
      ((⊥ : Ideal (Polynomial k)).Fiber (𝒜 j)) : ℚ) = P.eval (j : ℚ))
    (closed : ∀ t : k, ∃ N : ℕ, ∀ j ≥ N, (Module.finrank k ((𝒜 j) ⧸
      Ideal.span {X - C t} • (⊤ : Submodule (Polynomial k) (𝒜 j))) : ℚ) = P.eval (j : ℚ)) :
    Flat (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) (𝒜 0)))) := by
  apply proj_flat_of_pointwise_eventual_fibreRank 𝒜 finite
  intro p hp hn
  have hm : p.IsMaximal := hp.isMaximal hn
  obtain ⟨t, ht⟩ := maximalIdeal_eq_ker_eval p hm
  obtain ⟨N, hN⟩ := generic
  obtain ⟨L, hL⟩ := closed t
  refine ⟨max N L, fun j hj ↦ ?_⟩
  rw [finrank_fibre_eq_quotient_at (𝒜 j) t p ht]
  have hspan : p = Ideal.span {X - C t} := ht.trans (ker_evalRingHom t)
  rw [hspan]
  exact_mod_cast (hL j ((le_max_right N L).trans hj)).trans (hN j ((le_max_left N L).trans hj)).symm

end

variable {k S : Type} [Field k] [CommRing S] [Algebra k[X] S]
  (𝒜 : ℕ → Submodule k[X] S) [GradedAlgebra 𝒜]

/-- On the geometric parameter line, equality of the Hilbert functions of the
evaluated graded components in all degrees at least N implies flatness of Proj. -/
theorem proj_flat_of_eventual_fibreHilbert [IsAlgClosed k] [Algebra k S] [IsScalarTower k k[X] S]
    (N : ℕ) (h : ℕ → ℕ) (finite : ∀ j ≥ N, Module.Finite k[X] (𝒜 j))
    (constant : ∀ j ≥ N, ∀ t : k, Module.finrank k
      ((𝒜 j) ⧸ Ideal.span {X - C t} • (⊤ : Submodule k[X] (𝒜 j))) = h j) :
    Flat (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k[X] (𝒜 0)))) := by
  apply proj_flat_of_eventual_flat 𝒜 N
  intro j hj
  have := finite j hj
  exact flat_of_evaluated_quotients (𝒜 j) (h j) (constant j hj)

end DimensionGrowth.Katz
