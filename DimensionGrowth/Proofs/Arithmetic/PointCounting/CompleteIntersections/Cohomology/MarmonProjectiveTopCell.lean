/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonHyperplaneCohomology

/-! Top finite cohomology of projective space from its affine chart. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MvPolynomial
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections Stacks.AlgebraicGeometry.ProjPolyChart
namespace DimensionGrowth.Marmon
attribute [local instance] MvPolynomial.gradedAlgebra HasDerivedCategory.standard complementBinaryHasSheafify complementBinaryHasExt
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]
local notation "space" n:arg => AlgebraicGeometry.Proj (homogeneousSubmodule (Fin (n+1)) K)
local notation "line" n:arg m:arg => constantModuleSheaf (ZMod m) (Scheme.smallEtaleTopology (space n))

/-- The top group of every positive-dimensional projective space is cyclic
of the full coefficient order. The adjacent groups of the hyperplane
vanish by cohomological dimension. -/
def projectiveSpace_topConstantExt (n a : ℕ) :
    Ext (line (n+1) (2^(a+1))) (line (n+1) (2^(a+1))) (2*(n+1)) ≃+ ZMod (2^(a+1)) := by
  let m := 2^(a+1)
  let d := 2*(n+1)
  let g := coordinateHyperplane K n
  let j := (coordinateCell K n).val
  have : IsOpenImmersion j := (coordinateCell K n).property.1
  have : IsProper (projToSpecCoeff K (n+1)) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff K (n+1)
  let C := TauCeti.Compactification.ofHom j (projToSpecCoeff K (n+1)) (coordinateCell K n).property.2.1
  have ranges := (coordinateCell K n).property.2.2
  let F := projectiveConstantCoefficient (space (n+1)) m
  let S := openClosedShortComplex.{0,0} g j ranges F
  let seq := openClosedShortComplex_shortExact.{0,0} g j ranges F
  let adj := etaleAbelianInverseImageDirectImageAdj.{0,0} g
  let Z := AddCommGrpCat.of (ULift.{1} ℤ)
  let A := (constantSheaf (space (n+1)).smallEtaleTopology AddCommGrpCat.{1}).obj Z
  let G := (etaleAbelianInverseImage.{0,0} g).obj F
  let e := (etaleAbelianInverseImageConstantIso.{0,0} g).app Z
  have boundary (t : ℕ) (high : 2*n < t) : Subsingleton (Sheaf.H.{1} S.X₃ t) := by
    let atZ := (finiteConstantRestrictionSquare g m t).choose_spec.choose
    have hz : Subsingleton (Sheaf.H.{1} G t) :=
      atZ.toEquiv.subsingleton_congr.mp (projectiveSpace_constantExt_above K n a t high)
    let pull := Stacks.ExtAdjunction.extMap adj A G t
    have inj₁ := (Stacks.ExtAdjunction.extMap_bijective adj A G t).injective
    have inj₂ := (Stacks.ExtAdjunction.precomp_mk₀_bijective_of_isIso e.inv (Z := G) t).injective
    exact ⟨fun x y ↦ inj₁ (inj₂ (hz.elim _ _))⟩
  let inclusion := Sheaf.H.map S.f d
  have bij : Function.Bijective inclusion := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨z,hz⟩ := Sheaf.H.longSequence_exact₁ seq x hx (show (2*n+1)+1 = d by dsimp [d]; omega)
      rw [← hz, (boundary (2*n+1) (by omega)).elim z 0, map_zero]
    · intro x
      exact Sheaf.H.longSequence_exact₂ seq x ((boundary d (by dsimp [d]; omega)).elim _ 0)
  let openGroup := ((fourierStacksConstantCompactEquiv j (ZMod m) d).trans
    (fourierStacksConstantCompactExtEquiv j (ZMod m) d)).trans (complementCompactCyclicExt j m d)
  exact (finiteConstantRestrictionSquare g m d).choose.trans
    ((AddEquiv.ofBijective inclusion bij).symm.trans (openGroup.symm.trans
      (affineCell_compactTop K (n+1) a C).toLinearEquiv.toAddEquiv))

end DimensionGrowth.Marmon
