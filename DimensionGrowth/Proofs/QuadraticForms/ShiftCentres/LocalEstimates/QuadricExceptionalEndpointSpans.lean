/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHyperplanes
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootSingularPair
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputSingularSpan
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinarySectionDiscriminant
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres

/-! In the exceptional the quadric-span count in effective rank at least ten coordinates the
radical polars contain both w² and zw on H. These two actual derivatives bound the number of
possible spans before reduction. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Over an algebraically closed field of odd characteristic or characteristic zero, every normal flag of
the prescribed dimension lies on w=0 by the square polar. On that
plane a transverse polar is a nonzero quadric by the mixed polar zw,
so at most two distinct spans occur. -/
theorem quadricExceptionalEndpoint_spans_of_odd {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]
    {n m : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) (H : Submodule k (Vec k n))
    (w z : Vec k n →ₗ[k] k) (a b p t : Vec k n)
    (aT : a ∈ H ⊓ w.ker) (bH : b ∈ H) (pH : p ∈ H) (wp : w p = 1)
    (tT : t ∈ H ⊓ w.ker) (zt : z t = 1)
    (square : ∀ x ∈ H, eval x (polar F b) = (w x)^2)
    (mixed : ∀ x ∈ H, eval x (polar F a) = z x * w x)
    (dim : finrank k (H ⊓ w.ker : Submodule k (Vec k n)) = m+1) :
    ∃ Z₁ Z₂ : Set (Vec k n), ∀ (A S : Submodule k (Vec k n)) (r : ℕ),
      normalFlag F A S H r → finrank k S = m → (S : Set _) = Z₁ ∨ (S : Set _) = Z₂ := by
  let T := H ⊓ w.ker
  let Q := polar F p
  have cross := sharedRoot_cross hom w z 1 0 a p t pH tT.1 wp tT.2 zt
    (fun x hx ↦ by simpa using mixed x hx)
  have nonzero : ∃ x ∈ T, eval x Q ≠ 0 := by
    by_contra! van
    have eq := (hessian_doublePolar F a p t).trans (polar_vanishes_on_subspace van aT t tT)
    rw [← cubicHessian_triple_swap hom a t p,
      (hessian_isSymm F a).dotProduct_mulVec_comm (x := t) (y := p),cross] at eq
    exact one_ne_zero eq
  let e := ((finBasis k T).reindex (finCongr dim)).equivFun.symm
  let J := T.subtype.comp e.toLinearMap
  have range : LinearMap.range J = T := by
    rw [LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,Submodule.range_subtype]
  have nz : linearPullback J Q ≠ 0 := by
    obtain ⟨x,hx,nz⟩ := nonzero
    obtain ⟨v,rfl⟩ : x ∈ LinearMap.range J := range ▸ hx
    exact fun eq ↦ nz ((eval_linearPullback J v Q).symm.trans (eq ▸ map_zero _))
  obtain ⟨B,C,only⟩ := quadricHyperplane_alternatives nz
    (homogeneous_linearPullback J (cubicPolar_homogeneous hom p)).totalDegree_le
  refine ⟨J '' B,J '' C,?_⟩
  intro A S r flag ds
  have sub : S ≤ T := by
    intro x hx
    have hH := flag.2.1 hx
    have sq := (square x hH).symm.trans (normalFlag_sectionTangents flag hx bH)
    exact ⟨hH,(pow_eq_zero_iff (by decide : 2≠0)).mp sq⟩
  let W := S.comap J
  have imageW : W.map J = S := by
    rw [Submodule.map_comap_eq,range,inf_of_le_right sub]
  have inj : Function.Injective J := T.subtype_injective.comp e.injective
  have dw : finrank k W = m := by
    rw [((Submodule.equivMapOfInjective J inj W).finrank_eq),imageW,ds]
  have van (u : Vec k (m+1)) (hu : u ∈ W) : eval u (linearPullback J Q) = 0 :=
    (eval_linearPullback J u Q).trans (normalFlag_sectionTangents flag hu pH)
  have original : J '' (W : Set _) = (S : Set _) := congrArg SetLike.coe imageW
  rw [←original]
  exact (only W dw van).imp (congrArg (Set.image J)) (congrArg (Set.image J))

theorem quadricExceptionalEndpoint_spans {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {n m : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) (H : Submodule k (Vec k n))
    (w z : Vec k n →ₗ[k] k) (a b p t : Vec k n)
    (aT : a ∈ H ⊓ w.ker) (bH : b ∈ H) (pH : p ∈ H) (wp : w p = 1)
    (tT : t ∈ H ⊓ w.ker) (zt : z t = 1)
    (square : ∀ x ∈ H, eval x (polar F b) = (w x)^2)
    (mixed : ∀ x ∈ H, eval x (polar F a) = z x * w x)
    (dim : finrank k (H ⊓ w.ker : Submodule k (Vec k n)) = m+1) :
    ∃ Z₁ Z₂ : Set (Vec k n), ∀ (A S : Submodule k (Vec k n)) (r : ℕ),
      normalFlag F A S H r → finrank k S = m → (S : Set _) = Z₁ ∨ (S : Set _) = Z₂ :=
  quadricExceptionalEndpoint_spans_of_odd hom H w z a b p t aT bH pH wp tT zt square mixed dim

end DimensionGrowth
