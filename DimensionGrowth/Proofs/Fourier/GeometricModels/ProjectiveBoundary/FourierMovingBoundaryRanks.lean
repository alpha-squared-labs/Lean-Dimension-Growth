/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierPeriodicLocalization
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierFixedBoundaryEigenspaces
import all DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierFixedBoundaryEigenspaces
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.BoundaryCharacterScalarExtension

/-! Exact compact character multiplicity with arbitrary permutation of the boundary. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Module TensorProduct
open scoped TensorProduct Classical
namespace DimensionGrowth.Fourier
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V X : Scheme.{0}} (j : V ⟶ X) (b : X ≅ X)
    (pres : ∀ x, x ∈ Set.range j ↔ b.hom x ∈ Set.range j)
local notation "I" => {x : X // x ∉ Set.range j}

/-- Pullback of a function on the geometric boundary uses the permutation of
the actual points above the punctures. -/
def boundaryDeckPoint (x : I) : I := ⟨b.hom x,fun h ↦ x.prop ((pres x).mpr h)⟩
def boundaryDeckFunctions (S : Type) [Field S] : Module.End S (I → S) :=
  LinearMap.funLeft S S (boundaryDeckPoint j b pres)

private theorem boundaryDeckPoint_iterate (m : ℕ) (x : I) : ((boundaryDeckPoint j b pres)^[m] x).val = ((CategoryTheory.End.of b.hom)^m).asHom x.val := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply,pow_succ]
    exact ih (boundaryDeckPoint j b pres x)

theorem boundaryDeckFunctions_pow (S : Type) [Field S] {n : ℕ}
    (period : (CategoryTheory.End.of b.hom)^n = 1) : (boundaryDeckFunctions j b pres S)^n = 1 := by
  let τ := boundaryDeckPoint j b pres
  let A := boundaryDeckFunctions j b pres S
  have eval (m : ℕ) (v : I → S) (x : I) : ((A^m) v) x = v (τ^[m] x) := by
    induction m generalizing x with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ',mul_apply_eq_comp,Function.iterate_succ_apply]
      exact ih (τ x)
  ext v x
  have per : τ^[n] x = x := Subtype.ext ((boundaryDeckPoint_iterate j b pres n x).trans (by rw [period]; rfl))
  exact (eval n v x).trans (congrArg v per)

variable {S K : Type} [Field S] [Algebra (ZMod 2) S] [Field K] [IsAlgClosed K]
    [IsOpenImmersion j] (π : X ⟶ Spec (.of K)) [LocallyOfFiniteType π] [IrreducibleSpace X]
    [Finite {x : X // x ∉ Set.range j}] [Module.Finite (ZMod 2) (binaryOrdinaryFirst X)]
local notation "R" => ZMod 2
local notation "T" => compactBinaryDeckEnd j b pres
local notation "U" => binaryOrdinaryFirstPullback b

include π in
/-- For a periodic deck action the compact weight equals the ordinary weight
plus precisely the boundary permutation weight. No boundary orbit is assumed fixed. -/
theorem compactDeckRank_add_boundary {n : ℕ} (unit : (n:S) ≠ 0)
    (period : (CategoryTheory.End.of b.hom)^n = 1) (compactPeriod : (T)^n = 1)
    {μ : S} (root : μ^n = 1) (non : μ ≠ 1) :
    finrank S (End.eigenspace ((T).baseChange S) μ) =
      finrank S (End.eigenspace (boundaryDeckFunctions j b pres S) μ) +
        finrank S (End.eigenspace ((U).baseChange S) μ) := by
  classical
  let := Fintype.ofFinite (I)
  let idx := Equiv.refl (I)
  let δ := binaryFirstFromBoundary j π idx
  let t := binaryFirstToOrdinary j
  let c := TensorProduct.piScalarRight (R) S S (I)
  let d := (δ.baseChange S).comp c.symm.toLinearMap
  let τ := boundaryDeckPoint j b pres
  have ker := boundaryScalarExtension_ker (F:=S) δ (binaryFirstFromBoundary_eq_zero j π idx)
  have ex := boundaryScalarExtension_exact (F:=S) δ t (binaryFirstLocalization_exact j π idx)
  have bd (v : I → S) : (T).baseChange S (d v) = d (v ∘ τ) := by
    exact boundaryScalarExtension_pullback (F:=S) δ (fun _ : Unit ↦ τ) (fun _ ↦ T)
      (fun _ z ↦ binaryFirstFromBoundary_pullback j π idx b pres τ (fun _ ↦ rfl) z) () v
  have ord : t.comp (T) = (U).comp t := LinearMap.ext (binaryFirstToOrdinary_pullback j b pres)
  have sq := congrArg (LinearMap.baseChange S) ord
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at sq
  apply periodicLocalization_finrank d (t.baseChange S) _ _ _ ex
    (t.baseChange_surjective S (binaryFirstToOrdinary_surjective j π idx))
    (fun z ↦ (bd z).symm) (fun x ↦ LinearMap.congr_fun sq x) _ unit (boundaryDeckFunctions_pow j b pres S period)
    (by rw [←LinearMap.baseChange_pow,compactPeriod,LinearMap.baseChange_one]) root non
  intro x hx
  obtain ⟨a,e⟩ := (ker x).mp hx
  exact funext fun i ↦ (e (τ i)).trans (e i).symm
end DimensionGrowth.Fourier
