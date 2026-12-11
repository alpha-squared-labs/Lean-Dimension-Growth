/-
Portions copyright (c) 2026 The Tau Ceti contributors.
Released under Apache 2.0 as described in the Tau Ceti LICENSE.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The graded coordinate ring of a projective pencil. Degree
projections descend through a homogeneous ideal. The construction is
the homogeneous-quotient construction of TauCeti, specialized to the
nonnegative grading and the pinned mathlib direct-sum API. -/

@[expose] public noncomputable section
open scoped DirectSum
namespace DimensionGrowth.Katz

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] (I : HomogeneousIdeal 𝒜)

def quotientPieces (i : ℕ) : Submodule R (A ⧸ I.toIdeal) :=
  (𝒜 i).map (Ideal.Quotient.mkₐ R I.toIdeal).toLinearMap

instance : SetLike.GradedMonoid (quotientPieces I) where
  one_mem := ⟨1,SetLike.GradedOne.one_mem,map_one (Ideal.Quotient.mk I.toIdeal)⟩
  mul_mem _ _ _ _ := by
    rintro ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a*b,SetLike.mul_mem_graded ha hb,map_mul (Ideal.Quotient.mk I.toIdeal) _ _⟩

instance : GradedAlgebra (quotientPieces I) := by
  apply DirectSum.IsInternal.gradedAlgebra
  let π := Ideal.Quotient.mk I.toIdeal
  let proj (i : ℕ) : (A ⧸ I.toIdeal) →+ (A ⧸ I.toIdeal) :=
    QuotientAddGroup.map I.toIdeal.toAddSubgroup I.toIdeal.toAddSubgroup
      (GradedRing.proj 𝒜 i) (fun x hx ↦ I.isHomogeneous.mem_iff.mp hx i)
  have coord (i j : ℕ) (x : quotientPieces I j) :
      proj i x.val = if i = j then x.val else 0 := by
    obtain ⟨a,ha,eq⟩ := x.property
    rw [← eq]
    change π (GradedRing.proj 𝒜 i a) = _
    rw [GradedRing.proj_apply,DirectSum.decompose_of_mem 𝒜 ha]
    split_ifs with h
    · subst j
      simp [π]
    · simp [DirectSum.of_eq_of_ne _ _ _ h]
  let sum := DirectSum.coeAddMonoidHom (quotientPieces I)
  have component (v : ⨁ i, quotientPieces I i) (i : ℕ) : proj i (sum v) = (v i).val := by
    induction v using DirectSum.induction_on with
    | zero => simp
    | of j x =>
      rw [show sum (DirectSum.of _ j x) = x.val from DirectSum.coeAddMonoidHom_of ..,coord]
      split_ifs with h
      · subst j; simp
      · simp [DirectSum.of_eq_of_ne _ _ _ h]
    | add v w hv hw => simpa using congrArg₂ (· + ·) hv hw
  constructor
  · intro x y eq
    ext i
    rw [← component x i,← component y i]
    exact congrArg (proj i) eq
  · change Function.Surjective (DirectSum.coeLinearMap (quotientPieces I))
    apply LinearMap.range_eq_top.mp
    rw [DirectSum.range_coeLinearMap]
    change (⨆ i, (𝒜 i).map (Ideal.Quotient.mkₐ R I.toIdeal).toLinearMap) = ⊤
    rw [← Submodule.map_iSup,(DirectSum.Decomposition.isInternal 𝒜).submodule_iSup_eq_top,
      Submodule.map_top]
    exact LinearMap.range_eq_top.mpr Ideal.Quotient.mk_surjective

end DimensionGrowth.Katz
