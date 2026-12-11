/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.OriginalHyperplaneReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.FlagFieldsOfDefinition

/-! The image of the original integral points of a rational plane
in the actual residue field, and after any residue field extension. -/

public noncomputable section
open NumberField
namespace DimensionGrowth

variable {K : Type} [Field K] {n : ℕ}

theorem integralPlaneReduction_fieldExtension {k l : Type} [Field k] [Field l] [Algebra k l]
    (H : Submodule K (Vec K n)) (φ : 𝓞 K →+* k) :
    planeFieldExtension l (integralPlaneReduction H φ)=integralPlaneReduction H ((algebraMap k l).comp φ) := by
  let W := integralPlaneReduction H ((algebraMap k l).comp φ)
  have inc : integralPlaneReduction H φ ≤ planeFieldPoints k W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    exact Submodule.subset_span ⟨u,hu,rfl⟩
  apply le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨v,hv,rfl⟩
    exact inc hv
  · rintro _ ⟨u,hu,rfl⟩
    exact Submodule.subset_span ⟨φ ∘ u,Submodule.subset_span ⟨u,hu,rfl⟩,rfl⟩

private theorem inReduction_surjective [NumberField K] {k : Type} [Field k]
    (H : Submodule K (Vec K n)) (φ : 𝓞 K →+* k) (onto : Function.Surjective φ) (h : Vec (𝓞 K) n) :
    inReduction H (RingHom.ker φ) h ↔ φ ∘ h∈integralPlaneReduction H φ := by
  let S := {y | ∃ u : Vec (𝓞 K) n, (fun j ↦ (u j:K))∈H ∧ φ ∘ u=y}
  have lift (y) (hy : y∈Submodule.span k S) : y∈S := by
    induction hy using Submodule.span_induction with
    | mem _ h => exact h
    | zero => exact ⟨0,H.zero_mem,funext fun _ ↦ φ.map_zero⟩
    | add x y _ _ a b =>
      obtain ⟨u,hu,rfl⟩ := a
      obtain ⟨v,hv,rfl⟩ := b
      exact ⟨u+v,H.add_mem hu hv,funext fun _ ↦ φ.map_add ..⟩
    | smul c x _ a =>
      obtain ⟨u,hu,rfl⟩ := a
      obtain ⟨b,rfl⟩ := onto c
      exact ⟨b • u,H.smul_mem (b:K) hu,funext fun _ ↦ φ.map_mul ..⟩
  constructor
  · rintro ⟨u,hu,eq⟩
    exact Submodule.subset_span ⟨u,hu,funext fun i ↦ (sub_eq_zero.mp
      ((φ.map_sub ..).symm.trans (show φ (h i-u i)=0 from eq i))).symm⟩
  · intro mem
    obtain ⟨u,hu,eq⟩ := lift _ mem
    exact ⟨u,hu,fun i ↦ (φ.map_sub ..).trans (sub_eq_zero.mpr (congrFun eq i).symm)⟩

/-- For every rational plane the saturated integral reduction tests
the original displacements, in any field realization of a maximal
ideal. No choice of a basis or primitivity over the integers occurs. -/
theorem inReduction_iff_integralPlaneReduction [NumberField K] (H : Submodule K (Vec K n))
    {J : Ideal (𝓞 K)} [J.IsMaximal] {k : Type} [Field k] (φ : 𝓞 K →+* k)
    (res : RingHom.ker φ=J) (h : Vec (𝓞 K) n) :
    inReduction H J h ↔ φ ∘ h∈integralPlaneReduction H φ := by
  let := Ideal.Quotient.field J
  let q := Ideal.Quotient.mk J
  let ι := Ideal.Quotient.lift J φ (fun x hx ↦ show x ∈ RingHom.ker φ from res.symm ▸ hx)
  let := ι.toAlgebra
  have eq : (algebraMap (𝓞 K ⧸ J) k).comp q=φ := RingHom.ext fun _ ↦ rfl
  have planes := integralPlaneReduction_fieldExtension (l:=k) H q
  rw [eq] at planes
  have orig := inReduction_surjective H q Ideal.Quotient.mk_surjective h
  rw [show RingHom.ker q=J from Ideal.mk_ker] at orig
  rw [orig,←planes]
  change q ∘ h∈integralPlaneReduction H q ↔ q ∘ h∈planeFieldPoints (𝓞 K ⧸ J) (planeFieldExtension k (integralPlaneReduction H q))
  rw [planeFieldPoints_extension]

end DimensionGrowth
