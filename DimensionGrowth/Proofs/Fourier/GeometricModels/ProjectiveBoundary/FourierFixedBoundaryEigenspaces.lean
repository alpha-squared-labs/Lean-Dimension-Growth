/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBinaryJacobianDeck
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! Geometric punctures fixed individually add only trivial weights to first
cohomology. This allows any finite number of such punctures on the cover. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Module TensorProduct
open scoped TensorProduct
namespace DimensionGrowth.Fourier
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def eigenspaceEquiv_of_fixed_kernel {S M N : Type} [Field S]
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    (f : M →ₗ[S] N) (sur : Function.Surjective f) (A : End S M) (B : End S N)
    (sq : ∀ x, f (A x) = B (f x)) (fixed : ∀ x, f x = 0 → A x = x)
    (mu : S) (nontriv : mu ≠ 1) : A.eigenspace mu ≃ₗ[S] B.eigenspace mu := by
  let u : A.eigenspace mu →ₗ[S] B.eigenspace mu :=
    (f.comp (A.eigenspace mu).subtype).codRestrict _ fun x ↦ End.mem_eigenspace_iff.mpr
      ((sq x).symm.trans ((congrArg f (End.mem_eigenspace_iff.mp x.property)).trans (f.map_smul _ _)))
  apply LinearEquiv.ofBijective u
  refine ⟨(injective_iff_map_eq_zero u).mpr ?_,?_⟩
  · intro x hx
    have fx : f x = 0 := congrArg Subtype.val hx
    have sm : (mu-1) • x.val = 0 := by
      rw [sub_smul,one_smul,← End.mem_eigenspace_iff.mp x.property,fixed x fx,sub_self]
    exact Subtype.ext ((smul_eq_zero.mp sm).resolve_left (sub_ne_zero.mpr nontriv))
  · intro y
    obtain ⟨x,hx⟩ := sur y.val
    let z := A x - mu • x
    have fz : f z = 0 := by
      change f (A x - mu • x) = 0
      rw [map_sub,map_smul,sq,hx,End.mem_eigenspace_iff.mp y.property,sub_self]
    let c := (mu-1)⁻¹
    have sc : c • z - mu • (c • z) = -z := by
      rw [smul_smul,← sub_smul]
      have eq : c - mu*c = -1 := by
        dsimp [c]
        field_simp [sub_ne_zero.mpr nontriv]
        ring
      rw [eq,neg_one_smul]
    let w := x + c • z
    have eigen : A w = mu • w := by
      change A (x+c•z) = mu • (x+c•z)
      rw [map_add,map_smul,fixed z fz,smul_add,← sub_eq_zero]
      calc
        _ = z + (c • z - mu • (c • z)) := by dsimp [z]; abel
        _ = 0 := by rw [sc,add_neg_cancel]
    refine ⟨⟨w,End.mem_eigenspace_iff.mpr eigen⟩,Subtype.ext ?_⟩
    change f (x+c•z) = _
    rw [map_add,map_smul,fz,smul_zero,add_zero,hx]

variable {K S : Type} [Field K] [IsAlgClosed K] [Field S] [Algebra (ZMod 2) S]
    {V X : Scheme.{0}} (j : V ⟶ X) [IsOpenImmersion j] (π : X ⟶ Spec (.of K))
    [LocallyOfFiniteType π] [Finite {x : X // x ∉ Set.range j}]
    (b : X ≅ X) (pres : ∀ x, x ∈ Set.range j ↔ b.hom x ∈ Set.range j)
    (points : ∀ x : X, x ∉ Set.range j → b.hom x = x)

local notation "u" => binaryFirstToOrdinary j
/-- The geometric compact pullback as a binary-linear operator. -/
def compactBinaryDeckEnd : End (ZMod 2) (binaryCompactFirst j) :=
  (show binaryCompactFirst j →+ binaryCompactFirst j from ParameterProjectiveLine.binaryCompactFirstPullback j b pres).toZModLinearMap 2
local notation "a₀" => compactBinaryDeckEnd j b pres
local notation "b₀" => binaryOrdinaryFirstPullback b

/-- Forget compact support on binary cohomology after extending scalars to
any field. Every nontrivial eigenspace is preserved, even when the compactification
has several deleted points, provided the geometric automorphism fixes each one. -/
def fixedPuncturesEigenEquiv (mu : S) (nontriv : mu ≠ 1) :
    End.eigenspace ((a₀).baseChange S) mu ≃ₗ[S] End.eigenspace ((b₀).baseChange S) mu := by
  let idx := Equiv.refl {x : X // x ∉ Set.range j}
  let δ := binaryFirstFromBoundary j π idx
  have sur := binaryFirstToOrdinary_surjective j π idx
  have exact₀ := binaryFirstLocalization_exact j π idx
  have eq : (u).comp (a₀) = (b₀).comp (u) := LinearMap.ext (binaryFirstToOrdinary_pullback j b pres)
  have stable : (a₀).comp δ = δ := by
    ext1 v
    exact binaryFirstFromBoundary_pullback j π idx b pres id (fun i ↦ points i i.prop) v
  have linearSq := congrArg (LinearMap.baseChange S) eq
  rw [LinearMap.baseChange_comp,LinearMap.baseChange_comp] at linearSq
  have linearStable := congrArg (LinearMap.baseChange S) stable
  rw [LinearMap.baseChange_comp] at linearStable
  have tensorExact : Function.Exact (δ.baseChange S) ((u).baseChange S) :=
    lTensor_exact S exact₀ sur
  refine eigenspaceEquiv_of_fixed_kernel ((u).baseChange S) ((u).baseChange_surjective S sur)
    ((a₀).baseChange S) ((b₀).baseChange S) (fun x ↦ LinearMap.congr_fun linearSq x) ?_ mu nontriv
  intro x hx
  obtain ⟨z,rfl⟩ := (tensorExact x).mp hx
  exact LinearMap.congr_fun linearStable z
end DimensionGrowth.Fourier
