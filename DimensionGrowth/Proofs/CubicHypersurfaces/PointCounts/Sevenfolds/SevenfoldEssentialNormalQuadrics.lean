/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldLinearContact
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSingularPlaneOrthogonal
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeCentre
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import all DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import Mathlib.Algebra.MvPolynomial.Funext

/-! A common vertex of the quaternary normal quadrics reduces them to
ternary quadrics. Four independent ternary quadrics supply three mixed
Hessian columns on the cubic. The maximality of the linear component
then forces the supposed vertex direction to be zero. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {f : ℕ}

private theorem commonVertex_ternaryJacobian (M : NormalForms k 4 f) (large : 4≤f)
    {p : Vec k 4} (np : p≠0) (omitP : ∀ i,p∈vertex (M.outputs i)) :
    ∃ z,eval z (M.outputs (Fin.castLE large 0))≠0 ∧
      3≤(jacobian (M.outputs ∘ Fin.castLE large) z).rank := by
  classical
  obtain ⟨j,nj⟩ := Function.ne_iff.mp np
  change p j≠0 at nj
  let L : Vec k 3 →ₗ[k] Vec k 4 := LinearMap.pi (j.insertNth 0 (fun i : Fin 3 ↦ LinearMap.proj i))
  have split (x : Vec k 4) : ∃ (u : Vec k 3) (c : k),L u+c • p=x := by
    let c := x j/p j
    let u := j.removeNth (x-c • p)
    refine ⟨u,c,funext fun i ↦ ?_⟩
    induction i using j.succAboveCases with
    | x => simp [L,c,div_mul_cancel₀ _ nj]
    | p t => simp [L,u,Fin.removeNth]
  let Q := M.outputs ∘ Fin.castLE large
  let q (i : Fin 4) := linearPullback L (Q i)
  have ind := M.independent.comp (Fin.castLE large) (Fin.castLE_injective large)
  have indq : LinearIndependent k q := by
    refine Fintype.linearIndependent_iff.mpr fun a zero i ↦ Fintype.linearIndependent_iff.mp ind a ?_ i
    apply MvPolynomial.funext
    intro x
    obtain ⟨u,c,rfl⟩ := split x
    have atU := congrArg (eval u) zero
    have same (l : Fin 4) : eval (L u+c • p) (Q l)=eval (L u) (Q l) :=
      eval_add_vertex _ (omitP _) _ _
    change eval (L u+c • p) (∑ l,a l • Q l)=eval (L u+c • p) 0
    simp only [map_sum,smul_eq_C_mul,map_mul,eval_C,same,map_zero]
    simpa only [q,map_sum,smul_eq_C_mul,map_mul,eval_C,eval_linearPullback,map_zero] using atU
  obtain ⟨u,active,three⟩ := fourTernary_fullJacobian q
    (fun i ↦ homogeneous_linearPullback L (M.quadratic _)) indq 0
  have jac : jacobian q u=jacobian Q (L u)*L.toMatrix' := by
    ext i d
    exact gradientAt_linearPullback L (Q i) u d
  rw [jac] at three
  refine ⟨L u,?_,three.trans (rank_mul_le_left ..)⟩
  simpa only [q,Q,Function.comp_apply,eval_linearPullback] using active

/-- The four-variable normal outputs have no common vertex. The cubic
may have a vertex in the five-dimensional free space. -/
theorem sevenfold_normalOutputs_noCommonVertex {F : Poly k 9} (hom : F.IsHomogeneous 3)
    (irr : Irreducible F) (on : ∀ x,eval x F=0 → (hessian F x).rank≤6)
    (dim : affineDim (singularCone F)≤5) (M : NormalForms k 4 f) (large : 4≤f)
    (model : M.hasModel F) (p : Vec k 4) (omitP : ∀ i,p∈vertex (M.outputs i)) : p=0 := by
  classical
  by_contra np
  obtain ⟨z,active,three⟩ := commonVertex_ternaryJacobian M large np omitP
  obtain ⟨L,onto,values⟩ := model
  let T := (LinearMap.snd k (Vec k f) (Vec k 4)).comp L
  have ontoT : Function.Surjective T := fun y ↦ by
    obtain ⟨w,hw⟩ := onto (0,y)
    exact ⟨w,congrArg Prod.snd hw⟩
  have total := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ontoT,finrank_top,finrank_fin_fun,finrank_fin_fun] at total
  have size : finrank k T.ker=5 := by omega
  have killed (u : Vec k 9) (hu : u∈T.ker) (w : Vec k 9)
      (dead : ∀ i,T w∈vertex (M.outputs i)) : hessian F u *ᵥ w=0 := by
    let D : Poly k 4 →ₗ[k] Poly k 4 := ∑ j,T w j • (pderiv j).toLinearMap
    have dir (P : Poly k 4) : polar P (T w)=D P := by simp [D,polar]
    have vanish (i) : D (M.outputs i)=0 := (dir _).symm.trans (dead i)
    have second : polar (polar F u) w=0 := by
      rw [normalModel_freePolar M L values u (show (L u).2=0 from hu),polar_linearPullback]
      change linearPullback T (polar _ (T w))=0
      rw [dir,map_sum]
      simp only [map_smul,vanish,smul_zero,Finset.sum_const_zero,map_zero]
    funext i
    have eq := secondPolarValue hom (Pi.single i 1) w u
    rw [second,map_zero,cubicHessian_triple_swap hom,cubicHessian_mul_swap hom w u,single_one_dotProduct] at eq
    exact eq.symm
  have singular : (T.ker : Set _)⊆singularCone F := fun u hu ↦
    (cubicHessian_self_zero_iff hom u).mp (killed u hu u (fun i ↦ by
      change polar (M.outputs i) (T u)=0
      rw [show T u=0 from hu]
      simp [polar]))
  obtain ⟨x,zero,rank,_⟩ := normalModel_mixedHessian_of_jacobian hom M L onto values
    (Fin.castLE large) 0 z active
  have eq := sevenfold_singularSpace_hessianKernels hom irr on T.ker size singular dim
    ⟨x,zero,three.trans rank⟩
  obtain ⟨w,hw⟩ := ontoT p
  have member : w∈⨅ u : T.ker,(hessian F u.val).mulVecLin.ker :=
    (Submodule.mem_iInf _).mpr (fun u ↦ killed u.val u.property w (hw ▸ omitP))
  rw [eq] at member
  exact np (hw.symm.trans (show T w=0 from member))

/-- The linear singular fourfold of the cubic sevenfold classification has four or five
independent quaternary outputs. Their Jacobian has rank at most three
everywhere, and the quadrics jointly use all four normal coordinates. -/
theorem sevenfold_linearSpan_essentialNormals {K : Type} [Field K] [CharZero K] {F : Poly K 9}
    (geo : geoForm 3 F) (large : 8≤effective F) (image : affineDim (gaussCone (geometric F))≤5)
    (sing : affineDim (singularCone (geometric F))=5) (span : spanCase F 4) :
    ∃ s, ∃ M : NormalForms (Alg K) 4 s, M.hasModel (geometric F) ∧ (s=4 ∨ s=5) ∧
      (∀ y,(jacobian M.outputs y).rank≤3) ∧ ¬M.genericallyFinite ∧
      ∀ p,(∀ i,p∈vertex (M.outputs i)) → p=0 := by
  obtain ⟨s,M,model,outputs,rank,fib⟩ := sevenfold_linearSpan_nonfinite geo large image sing span
  have hom : (geometric F).IsHomogeneous 3 := geo.1.map _
  exact ⟨s,M,model,outputs,rank,fib,sevenfold_normalOutputs_noCommonVertex hom geo.2
    (cubicGaussImage_hessianRank hom geo.2 (dimAtMost_of_affineDim_le _ (d:=5) image))
    sing.le M (by omega) model⟩

end DimensionGrowth
