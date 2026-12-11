/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleClosedStalkCohomology
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-! On an irreducible geometric curve, a map which is an isomorphism on
the geometric generic stalk computes the same cohomology in degrees at
least two. The closed support of its kernel and cokernel can be infinite. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "Ab₀" => AddCommGrpCat.{0}

section Curve
variable {K : Type} [Field K] [IsAlgClosed K] {C : Scheme.{0}}
    [IrreducibleSpace C] [CompactSpace C] (p : C ⟶ Spec (.of K))
    [LocallyOfFiniteType p] (dim : topologicalKrullDim C ≤ 1)
local notation "Φ" => (Scheme.pointSmallEtale (geometricPoint (genericPoint C))).sheafFiber (A := Ab₀)

include p dim in
/-- The cohomology map itself is bijective, without a constructibility
assumption on either sheaf. -/
theorem fourierCurve_genericIso_cohomology {F G : Sheaf C.smallEtaleTopology Ab₀}
    (u : F ⟶ G) (generic : IsIso ((Φ).map u)) (d : ℕ) :
    Function.Bijective (Sheaf.H.map u (d+2)) := by
  let e := factorThruImage u
  let i := image.ι u
  have fac : e ≫ i = u := image.fac _
  have mapped : (Φ).map e ≫ (Φ).map i = (Φ).map u := ((Φ).map_comp e i).symm.trans (congrArg (Φ).map fac)
  have : Mono ((Φ).map e) := mono_of_mono_fac mapped
  have : Epi ((Φ).map i) := epi_of_epi_fac mapped
  have kerZero := (isZero_kernel_of_mono ((Φ).map e)).of_iso (PreservesKernel.iso Φ e)
  have cokerZero := (isZero_cokernel_of_epi ((Φ).map i)).of_iso (PreservesCokernel.iso Φ i)
  have kerVan (n : ℕ) := geometricCurveClosedStalks_positive p dim _ kerZero n
  have cokerVan (n : ℕ) := geometricCurveClosedStalks_positive p dim _ cokerZero n
  have sE := TauCeti.kernelSequence_shortExact e
  have sI := TauCeti.cokernelSequence_shortExact i
  have he : Function.Bijective (Sheaf.H.map e (d+2)) := by
    constructor
    · apply (injective_iff_map_eq_zero _).2
      intro x hx
      obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₂ sE x hx
      rw [← hy,(kerVan (d+1)).elim y 0,map_zero]
    · intro y
      exact Sheaf.H.longSequence_exact₃ sE y rfl ((kerVan (d+2)).elim _ 0)
  have hi : Function.Bijective (Sheaf.H.map i (d+2)) := by
    constructor
    · apply (injective_iff_map_eq_zero _).2
      intro x hx
      obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₁ sI x hx (n₀ := d+1) rfl
      rw [← hy,(cokerVan d).elim y 0,map_zero]
    · intro y
      exact Sheaf.H.longSequence_exact₂ sI y ((cokerVan (d+1)).elim _ 0)
  rw [← fac]
  simpa only [Function.Bijective, Function.Injective, Function.Surjective, Function.comp_apply,
    Sheaf.H.map_comp_apply] using hi.comp he

end Curve
end DimensionGrowth
