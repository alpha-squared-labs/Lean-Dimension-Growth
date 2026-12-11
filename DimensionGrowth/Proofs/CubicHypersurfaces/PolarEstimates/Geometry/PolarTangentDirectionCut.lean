/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.PrimeConeJacobianRank
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarFrequencySectionDimension
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSectionContact
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimension
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertDimension
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import all DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import Mathlib.RingTheory.Nullstellensatz

/-! Fix a singular point z of the quadratic-cubic intersection. On the
common zero locus of its directional derivatives, z is tangent to the
pair. Where the derivative of the cubic polar in direction z is nonzero,
its gradient is independent of the two conormals at a regular point.
The exceptional hyperplane has normal equal to the gradient of the
smooth cubic at z, so the hyperplane section dimension bound applies. -/

public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} {Q F : Poly k n}

omit [IsAlgClosed k] in
/-- An equation transverse to one tangent direction adds an independent
row to the Jacobian at a regular point of a pair. -/
private theorem polarTangent_thirdRank (D : Poly k n) (x z : Vec k n) (regular : ¬(jacobian ![Q,F] x).rank<2)
    (qz : eval x (polar Q z)=0) (fz : eval x (polar F z)=0)
    (transverse : eval x (polar D z)≠0) : 3≤(jacobian ![Q,F,D] x).rank := by
  let A := jacobian ![Q,F] x
  let B := jacobian ![Q,F,D] x
  let w := gradientAt D x
  let l := dotProductEquiv k (Fin n) z
  have criterion {r : ℕ} (M : Matrix (Fin r) (Fin n) k) : LinearIndependent k M.row ↔ r=M.rank := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,M.finrank_span_range_row,Fintype.card_fin]
  have cap := A.rank_le_card_height
  simp only [Fintype.card_fin] at cap
  have ind := (criterion A).mpr (by change ¬A.rank<2 at regular; omega)
  have contained : Submodule.span k (Set.range A.row)≤l.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact (eval_polar_eq_dot_gradient Q z x).symm.trans qz
    · exact (eval_polar_eq_dot_gradient F z x).symm.trans fz
  have outside : w∉Submodule.span k (Set.range A.row) := fun member ↦
    transverse ((eval_polar_eq_dot_gradient D z x).trans (contained member))
  have rows : B.row=Fin.snoc A.row w := by funext i j; fin_cases i <;> rfl
  exact ((criterion B).mp (rows ▸ ind.finSnoc outside)).le

/-- Over the algebraic closure, including in characteristic greater
than three, imposing the two directional polars at a nonzero singular
point drops the dimension of the original complete intersection. -/
theorem polarPair_fixedTangent_cut [NeZero (2:k)] [NeZero (3:k)] (width : 5≤n)
    (quad : Q.IsHomogeneous 2) (cubic : F.IsHomogeneous 3) (smooth : singularCone F⊆{0})
    (isolated : dimAtMost (singularCI ![Q,F]) 1) (z : Vec k n) (on : z∈singularCI ![Q,F]) (nz : z≠0) :
    dimAtMost {x | eval x Q=0 ∧ eval x F=0 ∧ eval x (polar Q z)=0 ∧ eval x (polar F z)=0} (n-3:ℕ) := by
  classical
  let E := {x : Vec k n | eval x Q=0 ∧ eval x F=0 ∧ eval x (polar Q z)=0 ∧ eval x (polar F z)=0}
  let v := gradientAt F z
  have nv : v≠0 := fun zero ↦ nz (smooth ⟨on.1 1,fun i ↦ congrFun zero i⟩)
  let sectionZ := homogeneousSection Q F (linForm v)
  have cut : dimAtMost sectionZ (n-3:ℕ) := dimAtMost_of_affineDim_le _
    (polarPair_frequencySectionDimension width quad cubic smooth isolated v nv).le
  have sing : dimAtMost (singularCI ![Q,F]) (n-3:ℕ) := dimAtMost_of_affineDim_le _
    ((affineDim_le_of_dimAtMost isolated).trans (by exact_mod_cast (show 1≤n-3 by omega)))
  let J := vanishingIdeal k E
  apply dimAtMost_of_affineDim_le
  apply quotientDimension_of_components J
  intro P hp
  have : P.IsPrime := hp.isPrime
  let V := zeroLocus k P
  have idealV : vanishingIdeal k V=P := IsPrime.vanishingIdeal_zeroLocus P
  have sub : V⊆E := by
    intro x hx
    exact ⟨hx Q (hp.le (show Q∈J from fun _ h ↦ h.1)),hx F (hp.le (show F∈J from fun _ h ↦ h.2.1)),
      hx (polar Q z) (hp.le (show polar Q z∈J from fun _ h ↦ h.2.2.1)),
      hx (polar F z) (hp.le (show polar F z∈J from fun _ h ↦ h.2.2.2))⟩
  have dimV : affineDim V=ringKrullDim (Poly k n ⧸ P) := by rw [affineDim,idealV]
  by_cases covered : V⊆singularCI ![Q,F] ∪ sectionZ
  · exact dimV.ge.trans (affineDim_le_of_dimAtMost (dimAtMost_subset covered (dimAtMost_union sing cut)))
  obtain ⟨x,hx,out⟩ := Set.not_subset.mp covered
  obtain ⟨qx,fx,qz,fz⟩ := sub hx
  have reg : ¬(jacobian ![Q,F] x).rank<2 := fun low ↦ out (Or.inl ⟨by
    simpa [Fin.forall_fin_succ] using And.intro qx fx,low⟩)
  have linear : eval x (linForm v)≠0 := fun zero ↦ out (Or.inr ⟨qx,fx,zero⟩)
  have nonzero : x ⬝ᵥ gradientAt F z≠0 := by simpa [linForm,dotProduct,mul_comm,v] using linear
  have second : eval x (polar (polar F z) z)≠0 := by
    rw [secondPolarValue cubic,cubicHessian_triple_swap cubic x z z,cubicHessian_mul_self cubic,dotProduct_smul]
    exact mul_ne_zero (NeZero.ne (2:k)) nonzero
  have rank := polarTangent_thirdRank (polar F z) x z reg qz fz second
  obtain ⟨d,_,size,_⟩ := independent_projective_coordinates P
  let fs : Fin 3 → Poly k n := ![Q,F,polar F z]
  have vanish (i : Fin 3) : fs i∈vanishingIdeal k V := by
    intro y hy
    obtain ⟨qy,fy,_,py⟩ := sub hy
    fin_cases i
    · exact qy
    · exact fy
    · exact py
  have cap := jacobian_rank_on_primeSet V (idealV ▸ hp.isPrime) (dimV.trans size) fs vanish x hx
  change (jacobian ![Q,F,polar F z] x).rank+d≤n at cap
  rw [size]
  exact_mod_cast (show d≤n-3 by omega)

end DimensionGrowth
