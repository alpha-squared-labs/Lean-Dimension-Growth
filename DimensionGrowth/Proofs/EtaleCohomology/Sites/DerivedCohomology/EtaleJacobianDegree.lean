/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.GeometricGroupSquare
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricCurveBrauer

/-! A geometric Jacobian realization of the degree-zero étale Picard
group supplies the divisibility input to the compact Kummer degree. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MonObj
open DimensionGrowth.GeometricGroup

namespace DimensionGrowth.EtaleCompactSections

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Pulling the scalar two back from the field makes it a unit on global
sections of every scheme over that field. -/
theorem twoUnit_of_base {K : Type*} [Field K] [NeZero (2 : K)] {X : Scheme}
    (f : X ⟶ Spec (.of K)) : IsUnit (2 : Γ(X, ⊤)) := by
  let g := (Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (NeZero.ne (2 : K))).map g.hom

variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2 : k)]
  (J : Over (Spec (.of k))) [GrpObj J] [IsCommMonObj J] [IsIntegral J.left]
  [IsSeparated J.hom] [LocallyOfFiniteType J.hom] [QuasiCompact J.hom]

/-- A parameter group whose field-valued points cover the degree-zero
classes supplies halves of all those classes. -/
theorem degreeZero_divide_of_jacobian {M : Type*} [AddCommGroup M]
    (degree : M →+ ℤ) (classes : Additive (Points J) →+ degree.ker)
    (onto : Function.Surjective classes) (z : M) (hz : degree z = 0) :
    ∃ w, (2 : ℕ) • w = z := by
  obtain ⟨P,hP⟩ := onto ⟨z,hz⟩
  obtain ⟨Q,hQ⟩ := square_points_surjective J P.toMul
  have eq : (2 : ℕ) • Additive.ofMul Q = P := congrArg Additive.ofMul hQ
  refine ⟨(classes (Additive.ofMul Q) : M), ?_⟩
  exact congrArg Subtype.val (((map_nsmul classes _ _).symm.trans (congrArg classes eq)).trans hP)

variable {U C : Scheme.{0}} [IsIntegral C] [CompactSpace C]
  (f : C ⟶ Spec (.of k)) [LocallyOfFiniteType f] (dim : topologicalKrullDim C = 1)
  (j : U ⟶ C) [IsOpenImmersion j] [Finite {x : C // x ∉ Set.range j}]
  (degree : Sheaf.H.{0} (etaleUnits C) 1 →+ ℤ)
  {oneClass : Sheaf.H.{0} (etaleUnits C) 1} (one : degree oneClass = 1)
  (classes : Additive (Points J) →+ degree.ker) (onto : Function.Surjective classes)

/-- The mod-two trace for a finitely punctured curve, given its degree
and a geometric Jacobian surjecting onto the degree-zero Picard group. -/
def compactDegreeOfJacobian : compactCohomology j (constantModTwoModule U) 2 ≃+ ZMod 2 :=
  (compactModTwoComparison k j f).trans (modTwoTopDegree C (twoUnit_of_base f) degree one
    (degreeZero_divide_of_jacobian J degree classes onto)
    (fun b _ ↦ (geometricCurve_units_H2 f dim).elim b 0))

/-- On a compact Kummer class the trace is the degree modulo two. -/
theorem compactDegreeOfJacobian_chern (z : Sheaf.H.{0} (etaleUnits C) 1) :
    compactDegreeOfJacobian J f dim j degree one classes onto
      ((compactModTwoComparison k j f).symm (modTwoChernClass C (twoUnit_of_base f) z)) = (degree z : ZMod 2) := by
  rw [compactDegreeOfJacobian, AddEquiv.trans_apply, AddEquiv.apply_symm_apply,
    modTwoTopDegree_chern]

end DimensionGrowth.EtaleCompactSections
