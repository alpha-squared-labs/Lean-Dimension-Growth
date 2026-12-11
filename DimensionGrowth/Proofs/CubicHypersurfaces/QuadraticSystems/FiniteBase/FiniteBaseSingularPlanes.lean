/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSingular
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierTopSupport
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFanoDimension
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldConeSingularLifts
import Mathlib.Tactic

/-! The finite set of singular free planes in the endpoint incidence estimates for quadratic
outputs. The argument works in the original coordinates in the presence of extra vertices. -/

public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.NormalForms

variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] {f n : ℕ}

theorem finiteBase_jacobian_ne_zero (M : NormalForms k 4 f) (gen : M.genericallyFinite)
    (base : M.base.Finite) (p : Vec k 4) (np : p≠0) : jacobian M.outputs p ≠ 0 := by
  intro zero
  have sub : ((k ∙ p : Submodule k (Vec k 4)) : Set _) ⊆ {x | (jacobian M.outputs x).rank≤0} := by
    intro x hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    have scaled : jacobian M.outputs (c • p)=0 := by
      ext i j
      change eval (c • p) (pderiv j (M.outputs i))=0
      rw [(M.quadratic i).pderiv.eval_smul,show eval p (pderiv j (M.outputs i))=0 from
        congrFun (congrFun zero i) j,mul_zero]
    simp [scaled]
  have cap := (affineDim_mono sub).trans (affineDim_le_of_dimAtMost (M.finiteBase_jacobianRank_dimension gen base 0))
  rw [subspace_affineDim,finrank_span_singleton np] at cap
  norm_num at cap

/-- Above a nonzero base direction some first derivative cuts the entire
inverse image of that line properly. The derivative is evaluated in the
original variables, using two different lifts with the same normal part. -/
theorem finiteBase_linePolar {F : Poly k n} (M : NormalForms k 4 f)
    (L : Vec k n →ₗ[k] Vec k f × Vec k 4) (onto : Function.Surjective L)
    (values : ∀ x, eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    (gen : M.genericallyFinite) (base : M.base.Finite) (p : M.base) :
    ∃ v x : Vec k n, (L x).2=p.val.rep ∧ eval x (polar F v)≠0 := by
  obtain ⟨i,j,nz⟩ : ∃ i j, (jacobian M.outputs p.val.rep) i j≠0 := by
    by_contra! zero
    exact M.finiteBase_jacobian_ne_zero gen base _ p.val.rep_ne_zero (Matrix.ext zero)
  obtain ⟨v,hv⟩ := onto (0,Pi.single j 1)
  have val (a : Vec k f) (x : Vec k n) (eq : L x=(a,p.val.rep)) :
      eval x (polar F v) =
        (∑ h,a h*eval p.val.rep (pderiv j (M.outputs h)))+eval p.val.rep (pderiv j M.residual) := by
    have der := normalModel_basePolar M L values x v (by rw [eq]; exact p.property)
    simpa [eq,hv,polar,Pi.single_apply,ite_smul] using der
  obtain ⟨x₀,h₀⟩ := onto (0,p.val.rep)
  obtain ⟨x₁,h₁⟩ := onto (Pi.single i 1,p.val.rep)
  by_cases nonzero : eval x₀ (polar F v)≠0
  · exact ⟨v,x₀,congrArg Prod.snd h₀,nonzero⟩
  refine ⟨v,x₁,congrArg Prod.snd h₁,?_⟩
  have residual : eval p.val.rep (pderiv j M.residual)=0 := by
    simpa using (val _ _ h₀).symm.trans (not_ne_iff.mp nonzero)
  simpa [val _ _ h₁,Pi.single_apply,ite_mul,residual,jacobian] using nz

private theorem finiteBase_lineSection {F : Poly k n} (M : NormalForms k 4 f)
    (L : Vec k n →ₗ[k] Vec k f × Vec k 4) (onto : Function.Surjective L)
    (values : ∀ x, eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    (gen : M.genericallyFinite) (base : M.base.Finite) (p : M.base)
    (N : Vec k n →ₗ[k] Vec k 4) (normal : ∀ x,N x=(L x).2) (surj : Function.Surjective N)
    (d : ℕ) (rd : finrank k N.ker=d) :
    dimAtMost {x : Vec k n | N x∈k ∙ p.val.rep ∧ x∈singularCone F} d := by
  let U := (k ∙ p.val.rep).comap N
  have rank := quotientComap_finrank N surj (k ∙ p.val.rep)
  rw [finrank_span_singleton p.val.rep_ne_zero,rd] at rank
  obtain ⟨v,x,hx,nz⟩ := M.finiteBase_linePolar L onto values gen base p
  have proper : ∃ y∈U, eval y (polar F v)≠0 := ⟨x,by
    change N x∈k ∙ p.val.rep
    rw [normal,hx]
    exact Submodule.mem_span_singleton_self _,nz⟩
  have upper : finrank k U≤d+1 := rank.symm.trans_le (by omega)
  apply dimAtMost_subset _ (subspaceCut_dimension (d:=d) U (polar F v) upper (fun _ ↦ proper))
  intro y hy
  refine ⟨hy.1,?_⟩
  rw [eval_polar_eq_dot_gradient,show gradientAt F y=0 from funext hy.2.2]
  exact dotProduct_zero _

/-- The singular cone is covered by the free plane and a proper polar
cut over each point of the finite projective base. -/
private theorem finiteBase_singularDimension {F : Poly k n} (M : NormalForms k 4 f)
    (model : M.hasModel F) (gen : M.genericallyFinite) (base : M.base.Finite) :
    affineDim (singularCone F) = (n-4:ℕ) := by
  obtain ⟨L,onto,values⟩ := model
  let N := (LinearMap.snd k (Vec k f) (Vec k 4)).comp L
  have surj : Function.Surjective N := fun t ↦ by
    obtain ⟨x,hx⟩ := onto (0,t)
    exact ⟨x,congrArg Prod.snd hx⟩
  have rk := N.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_fin_fun,finrank_fin_fun] at rk
  let d := n-4
  have rd : finrank k N.ker=d := by dsimp [d]; omega
  have dimZero : affineDim (N.ker : Set (Vec k n)) = d :=
    (subspace_affineDim N.ker).trans (congrArg (fun a : ℕ ↦ (a : WithBot ℕ∞)) rd)
  let S (p : M.base) := {x : Vec k n | N x∈k ∙ p.val.rep ∧ x∈singularCone F}
  have bounds (p : M.base) : dimAtMost (S p) d :=
    M.finiteBase_lineSection L onto values gen base p N (fun _ ↦ rfl) surj d rd
  let _ : Fintype M.base := base.fintype
  let e := (Fintype.equivFin M.base).symm
  have planeDim : dimAtMost (N.ker : Set (Vec k n)) d :=
    dimAtMost_of_affineDim_le (d:=d) (N.ker : Set (Vec k n)) dimZero.le
  have aboveBase := dimAtMost_iUnion_fin (d:=d) (S ∘ e) (fun i ↦ bounds (e i))
  have upper : dimAtMost (singularCone F) d := by
    refine dimAtMost_subset (d:=d) ?_ (dimAtMost_union (d:=d) planeDim aboveBase)
    intro x hx
    by_cases zero : N x=0
    · exact Or.inl zero
    let P := Projectivization.mk k (N x) zero
    have out : M.mapValue (N x)=0 := M.outputZero_of_gradientZero L onto values x (funext hx.2)
    obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep k (N x) zero
    have hp : P∈M.base := by
      change M.mapValue P.rep=0
      rw [←show (a:k) • N x=P.rep from rep,M.quadraticValue_scale,out,smul_zero]
    let p : M.base := ⟨P,hp⟩
    have mem : N x∈k ∙ P.rep := by
      rw [←show (a:k) • N x=P.rep from rep]
      exact Submodule.mem_span_singleton.mpr ⟨(↑a⁻¹:k),by rw [smul_smul,Units.inv_mul,one_smul]⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨e.symm p,?_⟩)
    change x∈S (e (e.symm p))
    rw [e.apply_symm_apply]
    exact ⟨mem,hx⟩
  have lower : (N.ker : Set _) ⊆ singularCone F := fun x hx ↦ M.singular_of_normalZero L values x hx
  exact (affineDim_le_of_dimAtMost upper).antisymm (dimZero ▸ affineDim_mono lower)

/-- The original singular cone has codimension four. All singular vector
spaces of that maximal dimension form a finite set over the algebraic
closure, also in the presence of extra vertices. -/
theorem finiteBase_singularPlanes {F : Poly k n} (M : NormalForms k 4 f) (model : M.hasModel F)
    (gen : M.genericallyFinite) (base : M.base.Finite) (large : 5≤n) :
    affineDim (singularCone F) = (n-4:ℕ) ∧
      {U : Submodule k (Vec k n) | finrank k U=n-4 ∧ (U:Set _) ⊆ singularCone F}.Finite := by
  have dim := M.finiteBase_singularDimension model gen base
  refine ⟨dim,(fourier_topComponents_finite (singularCone F) dim).of_injOn (f:=fun U : Submodule k (Vec k n) ↦ (U:Set _)) ?_
    SetLike.coe_injective.injOn⟩
  intro U hU
  have pos : finrank k U=(n-5)+1 := by have h := hU.1; omega
  exact ⟨subspace_zeroLocus U,(subspaceIdeal_dimension U pos).1.2.1,
    (subspace_affineDim U).trans (by rw [hU.1]),hU.2.trans (zeroLocus_vanishingIdeal_le _)⟩

end DimensionGrowth.NormalForms
