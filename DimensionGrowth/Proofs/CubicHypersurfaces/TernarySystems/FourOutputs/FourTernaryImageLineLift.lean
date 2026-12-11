/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryQuadricFibreDegree
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricGeometry
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldHessianIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import Mathlib.Algebra.MvPolynomial.Funext

/-! Pulling a projective line on a base-free four-output ternary quadratic
image back to a source line. The two quadrics cutting out its inverse
must have a common linear factor by plane intersection. -/
public noncomputable section
open MvPolynomial Module Matrix
open scoped Classical
namespace DimensionGrowth.NormalForms
variable {k : Type} [Field k] [IsAlgClosed k]

theorem fourTernary_sourceLine_of_imageLine (T : NormalForms k 3 4) (free : T.base=∅)
    (W : Submodule k (Vec k 4)) (dim : finrank k W=2)
    (inside : (W : Set _)⊆zeroLocus k (vanishingIdeal k (Set.range T.mapValue))) :
    ∃ A : Submodule k (Vec k 3),finrank k A=2 ∧ ∀ x∈A,T.mapValue x∈W := by
  let D := Fintype.linearCombination k T.outputs
  have inj : Function.Injective D := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
    (fun c h ↦ funext (Fintype.linearIndependent_iff.mp T.independent c h)))
  let V := (coordinateAnnihilator W).map D
  have cod := coordinateAnnihilator_rank W
  have size := (Submodule.equivMapOfInjective D inj (coordinateAnnihilator W)).finrank_eq
  have rank : 2≤finrank k V := by change finrank k (coordinateAnnihilator W)=finrank k V at size;omega
  have quad : ∀ g∈V,g.IsHomogeneous 2 := by
    rintro _ ⟨c,_,rfl⟩
    change Fintype.linearCombination k T.outputs c∈homogeneousSubmodule (Fin 3) k 2
    rw [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (T.quadratic i)
  have value (c : Vec k 4) (x : Vec k 3) : eval x (D c)=c ⬝ᵥ T.mapValue x := by
    simp [D,Fintype.linearCombination_apply,smul_eq_C_mul,dotProduct,NormalForms.mapValue]
  have cut (x : Vec k 3) : T.mapValue x∈W ↔ ∀ g∈V,eval x g=0 := by
    constructor
    · rintro hx _ ⟨c,hc,rfl⟩
      exact (value c x).trans ((mem_coordinateAnnihilator W c).mp hc _ hx)
    intro h
    rw [←coordinateAnnihilator_involutive W,mem_coordinateAnnihilator]
    intro c hc
    exact (dotProduct_comm ..).trans ((value c x).symm.trans (h _ (Submodule.mem_map_of_mem hc)))
  obtain ⟨L,lin,nz,div⟩ : ∃ L : Poly k 3,L.IsHomogeneous 1 ∧ L≠0 ∧ ∀ g∈V,L∣g := by
    by_contra! regular
    obtain ⟨fin,_⟩ := ternaryQuadrics_regularBase V rank quad regular
    let S := {p : Point k 3 | ∀ g∈V,p∈hypersurface g}
    let R := insert (0 : Vec k 4) ((fun p : Point k 3 ↦ T.mapValue p.rep) '' S)
    have finiteR : R.Finite := (fin.image _).insert _
    let _ := finiteR.fintype
    let ray (i : R) := (k ∙ i.val : Set (Vec k 4))
    have rays := finiteUnion_dim ray (d:=1) (fun i ↦ dimAtMost_of_affineDim_le _ (by
      rw [show affineDim (ray i)=(finrank k (k ∙ i.val):WithBot ℕ∞) from subspace_affineDim _]
      have le (u : Vec k 4) : finrank k (k ∙ u)≤1 := by
        by_cases hu : u=0
        · subst u;rw [Submodule.span_zero_singleton,finrank_bot];decide
        exact (finrank_span_singleton hu).le
      exact_mod_cast le i.val))
    have cap := affineDim_le_of_dimAtMost (dimAtMost_subset (S:=(W : Set _)) (fun y hy ↦ ?_) rays)
    · rw [subspace_affineDim,dim] at cap
      exact (by decide : ¬(2:WithBot ℕ∞)≤1) cap
    have inImage := inside hy
    rw [(T.baseFree_imageCone free).1.1] at inImage
    obtain ⟨x,rfl⟩ := inImage
    by_cases zero : x=0
    · exact Set.mem_iUnion.mpr ⟨⟨0,Set.mem_insert _ _⟩,by rw [zero,T.quadraticValue_origin];exact Submodule.zero_mem _⟩
    let p := Projectivization.mk k x zero
    obtain ⟨a,eq⟩ := Projectivization.exists_smul_eq_mk_rep k x zero
    have rep : (a:k) • x=p.rep := eq
    have scaled : T.mapValue p.rep=(a:k)^2 • T.mapValue x := by rw [←rep,T.quadraticValue_scale]
    have hp : p∈S := (cut _).mp (scaled.symm ▸ W.smul_mem _ hy)
    refine Set.mem_iUnion.mpr ⟨⟨_,Set.mem_insert_of_mem _ ⟨p,hp,rfl⟩⟩,Submodule.mem_span_singleton.mpr ⟨(a:k)⁻¹^2,?_⟩⟩
    change (a:k)⁻¹^2 • T.mapValue p.rep=T.mapValue x
    rw [scaled,smul_smul,←mul_pow,inv_mul_cancel₀ a.ne_zero,one_pow,one_smul]
  obtain ⟨v,hL⟩ := homogeneous_one lin
  let l := dotProductEquiv k (Fin 3) v
  have ev (x : Vec k 3) : eval x L=l x := by change eval x L=v ⬝ᵥ x;simp [hL,linForm,dotProduct]
  have nl : l≠0 := by
    intro zero
    apply nz (MvPolynomial.funext fun x ↦ (ev x).trans (by rw [zero,LinearMap.zero_apply,map_zero]))
  have width : finrank k l.ker+1=3 := (l.finrank_ker_add_one_of_ne_zero nl).trans (finrank_fin_fun k)
  refine ⟨l.ker,Nat.add_right_cancel (show finrank k l.ker+1=2+1 from width),fun x hx ↦ (cut x).mpr ?_⟩
  rintro g hg
  obtain ⟨u,rfl⟩ := div g hg
  rw [map_mul,ev,show l x=0 from hx,zero_mul]

end DimensionGrowth.NormalForms
