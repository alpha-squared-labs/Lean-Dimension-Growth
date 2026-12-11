/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.FunctionFields.FunctionFieldGaloisBrauer
import all DimensionGrowth.Proofs.AlgebraicGeometry.Curves.FunctionFields.FunctionFieldGaloisBrauer
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Tsen and the vanishing of the relative Brauer group remain valid over
an arbitrary algebraic extension of the rational function field. This
includes the fixed fields of closed subgroups of an absolute Galois group. -/

@[expose] public noncomputable section
open groupCohomology MvPolynomial
namespace DimensionGrowth.FunctionFieldTsen

variable (k K : Type*) [Field k] [IsAlgClosed k] [Field K] [Algebra (RatFunc k) K]
  [Algebra.IsAlgebraic (RatFunc k) K]
include k

/-- Descend the finite set of coefficients of a homogeneous equation to
one finite parameter extension before applying Tsen's theorem. -/
theorem algebraicExtension_C1 {σ : Type*} [Fintype σ] (P : MvPolynomial σ K) {d : ℕ}
    (hom : P.IsHomogeneous d) (positive : 0<d) (width : d<Fintype.card σ) :
    ∃ x : σ → K, x≠0 ∧ eval x P=0 := by
  classical
  let E := IntermediateField.adjoin (RatFunc k) (P.coeffs : Set K)
  have : FiniteDimensional (RatFunc k) E := inferInstanceAs
    (FiniteDimensional (RatFunc k) (IntermediateField.adjoin (RatFunc k) (P.coeffs : Set K)))
  let φ : E →+* K := E.val.toRingHom
  obtain ⟨Q,hQ⟩ := (mem_range_map_iff_coeffs_subset (f:=φ) (x:=P)).mpr
    (fun x hx ↦ ⟨⟨x,IntermediateField.subset_adjoin _ _ hx⟩,rfl⟩)
  have hhom : Q.IsHomogeneous d := by
    intro u hu
    apply hom
    rw [←hQ,coeff_map,map_ne_zero_iff _ φ.injective]
    exact hu
  obtain ⟨v,nv,zero⟩ := finiteExtension_C1 k Q hhom positive width
  refine ⟨φ ∘ v,fun eq ↦ nv (funext fun i ↦ φ.injective ((congrFun eq i).trans φ.map_zero.symm)),?_⟩
  rw [←hQ,←map_eval,zero,map_zero]

/-- All central finite-dimensional division algebras over any algebraic
parameter extension have degree one. -/
theorem algebraicExtension_division_finrank (D : Type*) [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] : Module.finrank K D=1 := by
  obtain ⟨n,hn,dim,F,hom,aniso⟩ := division_anisotropic_form K D
  have pos := Nat.pos_of_ne_zero (NeZero.ne n)
  by_contra ne
  have width : n<Fintype.card (Fin (Module.finrank K D)) := by
    rw [Fintype.card_fin,dim]
    have : n≠1 := fun e ↦ ne (by simp [dim,e])
    have : 1<n := by omega
    nlinarith
  obtain ⟨v,nv,ev⟩ := algebraicExtension_C1 k K F hom pos width
  exact nv (aniso v ev)

/-- Splitting of arbitrary central simple algebras over an algebraic
extension, with its actual matrix degree. -/
theorem algebraicExtension_matrix_algebra (A : Type*) [Ring A] [Algebra K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [FiniteDimensional K A] :
    ∃ (n : ℕ) (_ : NeZero n), Module.finrank K A=n^2 ∧ Nonempty (A ≃ₐ[K] Matrix (Fin n) (Fin n) K) :=
  IsSimpleRing.exists_algEquiv_matrix_of_forall_nonempty_algEquiv K A fun D ↦
    ⟨(AlgEquiv.ofBijective (Algebra.ofId K D) (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
      (algebraicExtension_division_finrank k K D))).symm⟩

/-- Finite Galois cocycles over the possibly infinite algebraic extension
are coboundaries by splitting their crossed product. -/
theorem algebraicExtension_finiteGalois_coboundary (L : Type*) [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (f : Gal(L/K) × Gal(L/K) → Lˣ)
    (hf : IsMulCocycle₂ f) : IsMulCoboundary₂ f := by
  let c : TwoCocycle K L := ⟨fun s t ↦ f (s,t),hf⟩
  let : Algebra.IsInvariant K L Gal(L/K) :=
    ⟨fun a ha ↦ (InfiniteGalois.mem_range_algebraMap_iff_fixed a).mpr ha⟩
  obtain ⟨n,hn,dim,⟨e⟩⟩ := algebraicExtension_matrix_algebra k K (CrossedProduct c)
  apply coboundary_of_module c ((Matrix.toLinAlgEquiv' (R:=K) (n:=Fin n)).toAlgHom.comp e.toAlgHom)
  rw [Module.finrank_fin_fun]
  rw [CrossedProduct.finrank_eq_finrank_sq] at dim
  exact Nat.pow_left_injective two_ne_zero dim.symm

end DimensionGrowth.FunctionFieldTsen
