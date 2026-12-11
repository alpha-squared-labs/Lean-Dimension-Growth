/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.ParameterProjectiveLinePicard
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleJacobianDegree

/-! The normalized compact mod-two degree of finitely punctured projective
lines, including the principal parameter open of the elliptic pencil. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open TauCeti.AlgebraicGeometry (WeilDivisor)

namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
section
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2 : k)]
  {U C : Scheme.{0}} [IsIntegral C] [CompactSpace C]
  (f : C ⟶ Spec (.of k)) [LocallyOfFiniteType f] (dim : topologicalKrullDim C = 1)
  (j : U ⟶ C) [IsOpenImmersion j] [Finite {x : C // x ∉ Set.range j}]
  (d : Sheaf.H.{0} (etaleUnits C) 1 ≃+ ℤ)

/-- If the Picard degree is an isomorphism, every finitely punctured open
has compact cohomology in degree two equal to ℤ/2. -/
def compactDegreeOfPicardEquiv : compactCohomology j (constantModTwoModule U) 2 ≃+ ZMod 2 :=
  (compactModTwoComparison k j f).trans (modTwoTopDegree C (twoUnit_of_base f) d.toAddMonoidHom
    (p := d.symm 1) (d.apply_symm_apply 1)
    (fun z hz ↦ ⟨0,by rw [smul_zero]; exact d.injective ((map_zero d).trans hz.symm)⟩)
    (fun b _ ↦ (geometricCurve_units_H2 f dim).elim b 0))

/-- The compact Kummer class of a Picard class has the parity of its
integral degree. -/
theorem compactDegreeOfPicardEquiv_chern (z : Sheaf.H.{0} (etaleUnits C) 1) :
    compactDegreeOfPicardEquiv f dim j d
      ((compactModTwoComparison k j f).symm (modTwoChernClass C (twoUnit_of_base f) z)) = (d z : ZMod 2) := by
  rw [compactDegreeOfPicardEquiv, AddEquiv.trans_apply, AddEquiv.apply_symm_apply, modTwoTopDegree_chern]
  rfl
end

namespace ParameterProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000
variable (k : Type) [Field k] [IsAlgClosed k] [NeZero (2 : k)]
local notation "ProjLine" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k)
local instance (priority := 3000) : IsIntegral ProjLine := lineIntegral k
local instance (priority := 3000) : LocallyOfFiniteType (lineBase k) := (lineProper k).toLocallyOfFiniteType
local instance (priority := 3000) : SmoothOfRelativeDimension 1 (lineBase k) := lineSmooth k
private theorem compactOfProper {X Y : Scheme} (f : X ⟶ Y) [IsProper f] [CompactSpace Y] :
    CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
local instance (priority := 3000) : CompactSpace ProjLine := by
  letI := lineProper k
  exact compactOfProper (lineBase k)

/-- The normalized trace on every finitely punctured open of the actual
binary projective line over a geometric field of characteristic different from two. -/
def compactDegree {U : Scheme.{0}} (j : U ⟶ ProjLine)
    [IsOpenImmersion j] [Finite {x : ProjLine // x ∉ Set.range j}] :
    compactCohomology j (constantModTwoModule U) 2 ≃+ ZMod 2 := by
  exact compactDegreeOfPicardEquiv (k := k) (C := ProjLine) (U := U) (lineBase k) (lineDimension k) j (etalePicardDegreeEquiv k)

/-- The compact Chern class is the parity of the sum of the usual orders. -/
theorem compactDegree_divisor {U : Scheme.{0}} (j : U ⟶ ProjLine)
    [IsOpenImmersion j] [Finite {x : ProjLine // x ∉ Set.range j}]
    (d : Sheaf.H.{0} (etaleCartierSequence ProjLine).X₃ 0) :
    compactDegree k j ((compactModTwoComparison k j (lineBase k)).symm
      (modTwoChernClass ProjLine (twoUnit_of_base (lineBase k))
        (Sheaf.H.δ (etaleCartierSequence_shortExact ProjLine) 0 1 rfl d))) =
      (WeilDivisor.degree (smoothCurveCartierWeilEquiv (lineBase k) (lineDimension k) d) : ZMod 2) := by
  exact (compactDegreeOfPicardEquiv_chern (k := k) (C := ProjLine) (U := U) (lineBase k) (lineDimension k) j (etalePicardDegreeEquiv k) _).trans
    (congrArg (fun a : ℤ ↦ (a : ZMod 2)) (etalePicardDegreeEquiv_divisor k d))

/-- The principal open of the pencil parameter line has compact cohomology
in degree two equal to ℤ/2 for every nonzero discriminant. -/
def parameterOpenCompactDegree (D : k[X]) (nz : D ≠ 0) :
    compactCohomology (parameterCompactification k D).j (constantModTwoModule (parameterOpen D)) 2 ≃+ ZMod 2 := by
  classical
  have : Finite {a : k // a ∈ D.roots} := Finite.of_injective
    (fun a : {x : k // x ∈ D.roots} ↦ (⟨a.val, Multiset.mem_toFinset.mpr a.property⟩ : ↥D.roots.toFinset))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun a : ↥D.roots.toFinset ↦ (a.val : k)) h))
  have : Finite {x : ProjLine // x ∉ Set.range (parameterCompactification k D).j} :=
    Finite.of_surjective _ (boundaryOfRoot_bijective k D nz).surjective
  exact compactDegree k (parameterCompactification k D).j

end ParameterProjectiveLine
end DimensionGrowth.EtaleCompactSections
