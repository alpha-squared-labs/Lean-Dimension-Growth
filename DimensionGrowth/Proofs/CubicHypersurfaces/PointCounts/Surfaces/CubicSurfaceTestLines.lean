/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLines
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! A finite choice of rational pencil axes. The axis is proper on the
cubic and contains no projective vertex. Both properties hold over the
ground field; all choices of axes precede the choice of the equation. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k]

abbrev cubicVertexSpace {n : ℕ} (F : Poly k n) :=
  LinearMap.ker (Fintype.linearCombination k (fun i ↦ pderiv i F))

/-- Euler's formula prevents all coordinate derivatives from being
multiples of a single nonzero directional derivative of a prime cubic. -/
theorem cubic_independent_partial {n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3)
    (irr : Irreducible F) (u : Vec k n) (outside : eval u F ≠ 0) :
    ∃ i, LinearIndependent k ![pderiv i F, polar F u] := by
  classical
  let Q := polar F u
  have value : eval u Q = 3 * eval u F := by
    have eq := congrArg (eval u) hom.sum_X_mul_pderiv
    simpa only [Q, polar, smul_eq_C_mul, map_sum, map_mul, eval_C, eval_X,
      nsmul_eq_mul, map_ofNat, Nat.cast_ofNat] using eq
  have nq : Q ≠ 0 := fun h ↦ (mul_ne_zero (by norm_num) outside)
    (value.symm.trans (h ▸ map_zero _))
  by_contra! none
  have multiples (i : Fin n) : ∃ a : k, a • Q = pderiv i F := by
    by_contra! h
    exact none i (linearIndependent_fin2.mpr ⟨nq,h⟩)
  choose a ha using multiples
  let L := linForm a
  have eq : L*Q = 3*F := by
    calc
      _ = ∑ i, X i * pderiv i F := by
        rw [show L = ∑ i, C (a i)*X i from rfl, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← ha i, smul_eq_C_mul]; ring
      _ = _ := by simpa only [nsmul_eq_mul, Nat.cast_ofNat] using hom.sum_X_mul_pderiv
  have nl : L ≠ 0 := left_ne_zero_of_mul (eq ▸ mul_ne_zero (by norm_num) irr.ne_zero)
  have deg : F.totalDegree = 3 := hom.totalDegree irr.ne_zero
  have low : L.IsHomogeneous 1 := (homogeneousSubmodule (Fin n) k 1).sum_mem
    fun i _ ↦ (isHomogeneous_X k i).C_mul _
  rcases irr.prime.dvd_or_dvd (show F ∣ L*Q from ⟨3,eq.trans (mul_comm ..)⟩) with h | h
  · have := (totalDegree_le_of_dvd_of_isDomain h nl).trans low.totalDegree_le
    omega
  · have := (totalDegree_le_of_dvd_of_isDomain h nq).trans (cubicPolar_homogeneous hom u).totalDegree_le
    omega

/-- A finite set of axes valid for every integral cubic in four variables.
Rank-two axes are spanned by an integer grid point and a coordinate vector. -/
theorem cubicSurface_testAxes (k : Type) [Field k] [CharZero k] :
    ∃ axes : Finset (Submodule k (Vec k 4)), (∀ L ∈ axes, finrank k L = 2) ∧
      ∀ F : Poly k 4, F.IsHomogeneous 3 → Irreducible F →
        ∃ L ∈ axes, L ∉ surfaceLines F ∧ Disjoint L (cubicVertexSpace F) := by
  classical
  let axis (p : (Fin 4 → Fin 4) × Fin 4) := Submodule.span k
    ({fun i ↦ ((p.1 i).val : k), Pi.single p.2 (1:k)} : Set (Vec k 4))
  let axes := Set.range axis ∩ {L : Submodule k (Vec k 4) | finrank k L = 2}
  have finite : axes.Finite := (Set.finite_range axis).inter_of_left _
  refine ⟨finite.toFinset,fun _ h ↦ (finite.mem_toFinset.mp h).2,?_⟩
  intro F hom irr
  obtain ⟨v,hv⟩ := boundedPolynomialValue F irr.ne_zero hom.totalDegree_le
  let u : Vec k 4 := fun j ↦ ((v j).val : k)
  obtain ⟨i,hi⟩ := cubic_independent_partial hom irr u hv
  let w : Vec k 4 := Pi.single i (1:k)
  let D := Fintype.linearCombination k (fun j ↦ pderiv j F)
  have dw : D w = pderiv i F := by
    change (∑ j, w j • pderiv j F) = _
    simp [w,Pi.single_apply,ite_smul]
  have du : D u = polar F u := rfl
  have pu : polar F u ≠ 0 := hi.ne_zero 1
  have ind : LinearIndependent k ![w,u] := linearIndependent_fin2.mpr
    ⟨fun h ↦ pu (du.symm.trans ((congrArg D (show u = 0 from h)).trans D.map_zero)), fun a h ↦ (linearIndependent_fin2.mp hi).2 a
      (by change a • polar F u = pderiv i F; rw [← du, ← dw, ← map_smul]; exact congrArg D h)⟩
  let L := axis (v,i)
  have span : Set.range ![w,u] = ({u,w} : Set _) := by ext x; simp [or_comm]
  have rank : finrank k L = 2 := by
    change finrank k (Submodule.span k ({u,w} : Set _)) = 2
    rw [← span, finrank_span_eq_card ind, Fintype.card_fin]
  have mem : L ∈ axes := ⟨⟨(v,i),rfl⟩,rank⟩
  have inc : u ∈ L := Submodule.subset_span (Set.mem_insert u _)
  refine ⟨L,finite.mem_toFinset.mpr mem,fun line ↦ hv (line.2 u inc),
    Submodule.disjoint_def.mpr ?_⟩
  intro x hx hk
  change x ∈ Submodule.span k ({u,w} : Set _) at hx
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hx
  have zero : a • polar F u + b • pderiv i F = 0 := by
    simpa only [map_add, map_smul, du, dw] using (show D (a • u+b • w) = 0 from hk)
  have co := Fintype.linearIndependent_iff.mp hi ![b,a] (by
    simpa [Fin.sum_univ_two,add_comm] using zero)
  simp [show b = 0 from co 0,show a = 0 from co 1]

end DimensionGrowth
