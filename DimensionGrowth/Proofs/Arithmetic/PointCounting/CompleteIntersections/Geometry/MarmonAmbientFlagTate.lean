/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveTopCell

/-! The even cohomology of projective space restricts equivariantly
to the top degree of the corresponding coordinate subspace. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MvPolynomial
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections Stacks.AlgebraicGeometry.ProjPolyChart
namespace DimensionGrowth.Marmon
attribute [local instance] HasDerivedCategory.standard MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] [NeZero (2 : Alg k)]
local notation "K" => Alg k
local notation "ambient" n:arg => AlgebraicGeometry.Proj (homogeneousSubmodule (Fin (n+1)) (K))
local notation "line" n:arg a:arg => constantModuleSheaf (ZMod (2^(a+1))) (Scheme.smallEtaleTopology (ambient n))
local notation "group" n:arg a:arg i:arg => Ext (line n a) (line n a) i
variable (p q : ℕ) [Fact p.Prime] [CharP k p]
local notation "Fr" n:arg a:arg i:arg => constantExtRestriction (ZMod (2^(a+1))) (ambientGeometricFrobenius (k := k) n p q) i

/-- Repeated restriction to coordinate hyperplanes compares the degree 2d
group with the top group of d-space, including geometric Frobenius. -/
theorem coordinateFlag_evenRestriction (d n a : ℕ) (le : d ≤ n) :
    ∃ e : (group n a (2*d)) ≃+ (group d a (2*d)),
      ∀ x, e ((Fr n a (2*d)) x) = (Fr d a (2*d)) (e x) := by
  induction n, le using Nat.le_induction with
  | base => exact ⟨AddEquiv.refl _, fun _ ↦ rfl⟩
  | succ n hn ih =>
    obtain ⟨e,comm⟩ := ih
    let m := 2^(a+1)
    have : NeZero m := ⟨pow_ne_zero _ (by decide)⟩
    have : IrreducibleSpace (ambient n) := irreducibleSpace_proj (K) n
    let u := coordinateHyperplane (K) n
    have c := coordinateHyperplane_comparison (K) n (2*d) a (by omega)
    let h := AddEquiv.ofBijective (constantExtRestriction (ZMod m) u (2*d)) ⟨c.1,c.2 (by omega)⟩
    refine ⟨h.trans e, fun x ↦ ?_⟩
    change e (constantExtRestriction (ZMod m) u _ ((Fr (n+1) a (2*d)) x)) = _
    rw [← finiteConstantRestriction_naturality m u _ _ (coordinateHyperplane_frobenius (k := k) n p q), comm]
    rfl

/-- With all odd groups already zero, the full ambient Tate input follows
from cyclicity and the scalar action in the individual top degrees. -/
theorem ambientFiniteTate_of_top (N : ℕ)
    (top : ∀ d : ℕ, 0 < d → 2*d < N → ∀ a : ℕ,
      Nonempty ((group d a (2*d)) ≃+ ZMod (2^(a+1))) ∧
        ∀ x, (Fr d a (2*d)) x = (Fintype.card k)^d • x) :
    ambientFiniteTate (k := k) N p q := by
  intro i pos small
  split_ifs with parity
  · have even : i = 2*(i/2) := by omega
    let d := i/2
    have hi : i = 2*d := even
    have hd : 0 < d := by omega
    have hs : 2*d < N := by omega
    have result (a : ℕ) := coordinateFlag_evenRestriction (k := k) p q d N a (by omega)
    constructor
    · intro a
      rw [hi]
      exact (top d hd hs a).1.map fun t ↦ (result a).choose.trans t
    · intro a x
      have scalar (j : ℕ) (hj : j = 2*d) (y : group N a j) :
          (Fr N a j) y = (Fintype.card k)^d • y := by
        subst j
        obtain ⟨e,h⟩ := result a
        exact e.injective (by rw [h, (top d hd hs a).2, map_nsmul])
      exact scalar i hi x
  · exact projectiveSpace_oddConstantExt (Alg k) N 0 i (by omega)

/-- The affine cell supplies a cyclic generator at every precision, leaving
only the scalar action on positive top degrees. -/
theorem ambientFiniteTate_of_topScalar (N : ℕ)
    (scalar : ∀ d : ℕ, 2*(d+1) < N → ∀ (a : ℕ) (x : group (d+1) a (2*(d+1))),
      (Fr (d+1) a (2*(d+1))) x = (Fintype.card k)^(d+1) • x) :
    ambientFiniteTate (k := k) N p q := by
  apply ambientFiniteTate_of_top (k := k) p q N
  rintro (_ | d) hd hs a
  · omega
  · exact ⟨⟨projectiveSpace_topConstantExt (Alg k) d a⟩, scalar d hs a⟩

end DimensionGrowth.Marmon
