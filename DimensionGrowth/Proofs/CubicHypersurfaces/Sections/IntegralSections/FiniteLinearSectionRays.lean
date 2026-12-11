/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionSeparation
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionFibres

/-! A finite projective linear section, including a specified centre
of projection, is bounded by the embedded degree of the source. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- A list of representatives of all distinct rays in a linear section
costs at least one unit of the original degree per ray. -/
theorem finiteLinearSection_rayCount {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n d δ : ℕ}
    (I : Ideal (Poly k n)) (proj : IsProjectiveIdeal I) (degree : DimDegree I d δ) (pos : 0<δ)
    (W : Submodule k (Vec k n)) (T : Finset (Vec k n))
    (on : ∀ x∈T,x∈zeroLocus k I ∧ x∈W ∧ x≠0)
    (rays : ∀ x∈T, ∀ z∈T,z∈k ∙ x → z=x)
    (cover : ∀ x∈zeroLocus k I,x∈W → ∃ z∈T,x∈k ∙ z) : T.card≤δ := by
  classical
  obtain ⟨row,_,avoid⟩ := separating_fibre_row (T : Set _) T.finite_toSet (Set.ncard_coe_finset T).le (0 : Vec k n)
  let H := linForm (fun j ↦ (row j:k))
  have hom : H.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ (fun j _ ↦ (isHomogeneous_X k j).C_mul _)
  have nz (x) (hx : x∈T) : eval x H≠0 := by
    intro h
    apply (on x hx).2.2
    exact avoid x hx (by simpa [H,linForm] using h)
  let norm (x : Vec k n) := (eval x H)⁻¹ • x
  have inj : Set.InjOn norm (T : Set _) := by
    intro x hx z hz eq
    have same := congrArg (fun v : Vec k n ↦ eval z H • v) eq
    change eval z H • ((eval x H)⁻¹ • x)=eval z H • ((eval z H)⁻¹ • z) at same
    rw [smul_smul,smul_smul,mul_inv_cancel₀ (nz z hz),one_smul] at same
    exact (rays x hx z hz (Submodule.mem_span_singleton.mpr ⟨_,same⟩)).symm
  obtain ⟨forms,linear,locus⟩ := subspace_linearEquations W
  let L : Fin (forms.length+1) → Poly k n := Fin.cons H (fun i ↦ forms.get i)
  let y : Vec k (forms.length+1) := Fin.cons 1 (0 : Vec k forms.length)
  have inW (x : Vec k n) : x∈W ↔ ∀ i : Fin forms.length,eval x (forms.get i)=0 := by
    change x∈(W : Set _) ↔ _
    rw [←locus,zeroLocus_span]
    refine ⟨fun h i ↦ h _ (forms.get_mem i),fun h f hf ↦ ?_⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hf
    exact h i
  have test (x : Vec k n) : (∀ i,eval x (L i)=y i) ↔ eval x H=1 ∧ x∈W := by
    refine ⟨fun h ↦ ⟨h 0,(inW x).mpr (fun i ↦ h i.succ)⟩,fun ⟨one,mem⟩ i ↦ ?_⟩
    cases i using Fin.cases with
    | zero => exact one
    | succ i => exact (inW x).mp mem i
  have eq : {x∈zeroLocus k I | ∀ i,eval x (L i)=y i}=(T.image norm : Set _) := by
    ext x
    constructor
    · rintro ⟨hx,vals⟩
      obtain ⟨one,hw⟩ := (test x).mp vals
      obtain ⟨z,hz,ray⟩ := cover x hx hw
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp ray
      have scalar : a*eval z H=1 := by simpa only [hom.eval_smul,pow_one] using one
      have inv := (eq_div_iff (nz z hz)).mpr scalar
      exact Finset.mem_image.mpr ⟨z,hz,congrArg (fun t : k ↦ t • z) (by simpa using inv.symm)⟩
    · rintro h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      exact ⟨homogeneous_zeroLocus_smul I proj.1 (on z hz).1 _,(test _).mpr
        ⟨by simp [norm,hom.eval_smul,nz z hz],W.smul_mem _ (on z hz).2.1⟩⟩
  have bound := finiteLinearFibre_card I proj degree pos L (Fin.forall_fin_succ.mpr ⟨hom,fun i ↦ linear _ (forms.get_mem i)⟩)
    y (fun h ↦ one_ne_zero (congrFun h 0)) (eq ▸ (T.image norm).finite_toSet)
  simpa only [eq,Set.ncard_coe_finset,Finset.card_image_of_injOn inj] using bound

end DimensionGrowth
