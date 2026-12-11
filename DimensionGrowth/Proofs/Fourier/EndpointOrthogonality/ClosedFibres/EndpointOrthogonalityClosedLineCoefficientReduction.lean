/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineFiniteModules
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffineLineAdicTrace

/-! Every surjection of finite coefficients of invertible exponent is
surjective on top compact cohomology. This applies to the actual constant
coefficient reduction in the untwisted prime-power tower. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [IsAlgClosed K]
local notation "P" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
local notation "T" => standardLineProjectiveCompactification K
local notation "j" => parameterLineChart K
local notation "Ab" => AddCommGrpCat.{0}
local notation "C" => constantSheaf (P).smallEtaleTopology Ab
local instance : LocallyOfFiniteType (lineBase K) := (lineProper K).toLocallyOfFiniteType
variable (m : ℕ) (unit : (m : K) ≠ 0)
local notation "M" => ModuleCat.{0} (ZMod m)
local notation "D" => forget₂ M Ab

include unit in
private theorem completeHigher (N : M) [Finite N] (n : ℕ) :
    Subsingleton (Sheaf.H.{0} ((C).obj ((D).obj N)) (n+3)) := by
  have : Finite {x : P // x ∉ Set.range (T).j} := by
    rw [standardLineProjective_chart]
    apply Finite.of_injective (fun _ ↦ ())
    intro x y _
    exact Subtype.ext (((notMem_parameterLineChart_iff _ _).mp x.property).trans
      ((notMem_parameterLineChart_iff _ _).mp y.property).symm)
  let : Finite {x : (T).Xbar // x ∉ Set.range (T).j} := this
  let q := AddEquiv.ofBijective (Sheaf.H.map (compactConstantInclusion (T).j N) (n+3))
    (compactConstantCohomology_finiteBoundary (T).j (lineBase K) N (n+1))
  have van := closedLineFiniteModule_compact_off K m unit N (n+3) (by omega)
  exact ⟨fun x y ↦ q.symm.injective (van.elim _ _)⟩

include unit in
/-- On the complete geometric line all surjections of finite modules of
invertible exponent induce surjections on second cohomology. -/
theorem closedLineFiniteCoefficient_complete_surjective {N V : M} [Finite N] (g : N ⟶ V)
    (onto : Function.Surjective g) : Function.Surjective (Sheaf.H.map ((C).map ((D).map g)) 2) := by
  have : Epi g := (ModuleCat.epi_iff_surjective _).mpr onto
  let A : M := kernel g
  have : Finite A := Finite.of_injective (kernel.ι g) ((ModuleCat.mono_iff_injective (kernel.ι g)).mp inferInstance)
  have seq := (TauCeti.kernelSequence_shortExact g).map_of_exact ((D) ⋙ (C))
  exact Sheaf.H.map_g_surjective seq 2 3 rfl (completeHigher K m unit A 0)

/-- Reduction on actual compact groups induced by the homomorphism of
constant coefficient sheaves on the proper compactification. -/
def closedLineConstantReduction {a b : ℕ} (h : a ∣ b) (d : ℕ) :
    affineLineConstantGroup K b d →+ affineLineConstantGroup K a d :=
  Sheaf.H.map (punctureCoefficientMap (j) ((C).map (AddCommGrpCat.ofHom
    (ZMod.castHom h (ZMod a)).toAddMonoidHom))) d

/-- The compact-to-complete comparison commutes with any coefficient map. -/
theorem closedLineRestriction_natural {A B : Ab} (g : A ⟶ B) (d : ℕ)
    (x : compactCohomology (j) (openIntegralModel (j) ((C).obj A)) (d+2)) :
    affineLineCompactRestriction K ((C).obj B) d
      (Sheaf.H.map (punctureCoefficientMap (j) ((C).map g)) (d+2) x) =
      Sheaf.H.map ((C).map g) (d+2) (affineLineCompactRestriction K ((C).obj A) d x) := by
  rw [affineLineCompactRestriction_apply, affineLineCompactRestriction_apply,
    ← Sheaf.H.map_comp_apply, punctureInclusion_naturality, Sheaf.H.map_comp_apply]

/-- Every top compact class lifts along each divisible reduction of orders
prime to the characteristic. -/
theorem closedLineConstantReduction_surjective {a b : ℕ} (h : a ∣ b) (unit : (b : K) ≠ 0) :
    Function.Surjective (closedLineConstantReduction K h 2) := by
  have : NeZero b := ⟨by intro z; exact unit (by simp [z])⟩
  let ρ := ZMod.castHom h (ZMod a)
  let : Module (ZMod b) (ZMod a) := Module.compHom (ZMod a) ρ
  let N := ModuleCat.of (ZMod b) (ZMod b)
  let V := ModuleCat.of (ZMod b) (ZMod a)
  let g : N ⟶ V := ModuleCat.ofHom (ρ.toAddMonoidHom.toZModLinearMap b)
  let A := AddCommGrpCat.of (ZMod a)
  let B := AddCommGrpCat.of (ZMod b)
  intro x
  obtain ⟨y,hy⟩ := closedLineFiniteCoefficient_complete_surjective K b unit g (ZMod.castHom_surjective h)
    (affineLineCompactRestriction K ((C).obj A) 0 x)
  refine ⟨(affineLineCompactRestriction K ((C).obj B) 0).symm y,?_⟩
  apply (affineLineCompactRestriction K ((C).obj A) 0).injective
  change affineLineCompactRestriction K _ 0 (Sheaf.H.map (punctureCoefficientMap _ _) 2 _) = _
  rw [closedLineRestriction_natural, AddEquiv.apply_symm_apply]
  exact hy

end DimensionGrowth.EndpointOrthogonality
