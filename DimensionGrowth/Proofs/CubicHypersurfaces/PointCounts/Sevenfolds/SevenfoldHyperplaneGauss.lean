/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldHyperplaneKernels
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldGeneralContact
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.HyperplaneSingularRank
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.HyperplaneSectionPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldSpaceIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A maximal singular fourfold spanning a hyperplane forces large
Gauss image. An active vertex of the section makes the entire boundary
of a large contact space singular. Its directions are killed by the
Hessian, since an active direction would give a singular point outside
the hyperplane containing the entire singular cone. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

omit [IsAlgClosed k] in
private theorem hyperplaneContact_kernel {F : Poly k 9} (hom : F.IsHomogeneous 3)
    {L H : Submodule k (Vec k 9)} (inside : singularCone F ⊆ (H:Set _))
    {a x : Vec k 9} (av : a∈sectionVertexSpace F H) (active : eval x (polar F a)≠0)
    (out : x∉H) (contact : linearGaussContact F x L) :
    ((L ⊓ H : Submodule k (Vec k 9)):Set _) ⊆ {p∈singularCone F | hessian F x *ᵥ p=0} := by
  let g := gradientAt F x
  have ag : a ⬝ᵥ g≠0 := fun h ↦ active ((eval_polar_eq_dot_gradient ..).trans h)
  have boundary (p : Vec k 9) (hp : p∈L ⊓ H) : p∈singularCone F := by
    have pol : a ⬝ᵥ gradientAt F p=0 := (eval_polar_eq_dot_gradient ..).symm.trans (av.2 p hp.2)
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (contact.2.2 p hp.1)
    rw [←hc,dotProduct_smul,smul_eq_mul] at pol
    have zero : gradientAt F p=0 := hc.symm.trans (by rw [(mul_eq_zero.mp pol).resolve_right ag,zero_smul])
    exact ⟨contact.2.1 p hp.1,fun i ↦ congrFun zero i⟩
  intro p hp
  refine ⟨boundary p hp,?_⟩
  have line := (k ∙ g).sub_mem ((k ∙ g).sub_mem (contact.2.2 _ (L.add_mem contact.1 hp.1))
    (contact.2.2 _ hp.1)) (contact.2.2 _ contact.1)
  rw [cubicGradient_add hom] at line
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (show hessian F x *ᵥ p∈k ∙ g from by simpa [g] using line)
  by_cases nc : c=0
  · rw [←hc,nc,zero_smul]
  let t := c⁻¹ • p
  have th : t∈L ⊓ H := (L ⊓ H).smul_mem _ hp
  have ht : hessian F x *ᵥ t=g := by rw [show t=c⁻¹ • p from rfl,mulVec_smul,←hc,inv_smul_smul₀ nc]
  have zero : gradientAt F (x-t)=0 := by
    rw [sub_eq_add_neg,cubicGradient_add hom,mulVec_neg,ht,show gradientAt F (-t)=0 from funext (boundary _ ((L ⊓ H).neg_mem th)).2]
    exact (add_zero _).trans (add_neg_cancel g)
  have back := inside (show x-t∈singularCone F from ⟨contact.2.1 _ (L.sub_mem contact.1 th.1),fun i ↦ congrFun zero i⟩)
  exact (out (by simpa using H.add_mem back th.2)).elim

/-- The Gauss cone has affine dimension at least six in the
hyperplane-span branch over any characteristic-zero ground field. -/
theorem sevenfold_hyperplaneSpan_largeGauss (hilbert : Claim.quadraticIdealOfSpan)
    {K : Type} [Field K] [CharZero K] {F : Poly K 9} (geo : geoForm 3 F) (eff : 8≤effective F)
    (sing : affineDim (singularCone (geometric F))=5) (span : spanCase F 1) :
    6≤affineDim (gaussCone (geometric F)) := by
  classical
  by_contra low
  let G := geometric F
  have hom : G.IsHomogeneous 3 := geo.1.map (algebraMap K (Alg K))
  obtain ⟨Z,comp,width⟩ := span
  let H := Submodule.span (Alg K) Z
  let A := sectionVertexSpace G H
  have geometry := hyperplaneSpan_componentGeometry hilbert geo (show singularCodim F 3 from ⟨5,sing,by decide⟩) comp width
  obtain ⟨total,dimA⟩ := geometry.2.2 eff
  have ds : finrank (Alg K) H+1=9 := width
  have da : finrank (Alg K) A=2 := by change finrank (Alg K) A+7=9 at dimA; omega
  have allSing : singularCone G ⊆ (H:Set _) := fun p hp ↦
    (show Submodule.span (Alg K) (singularCone G)≤H from total.le) (Submodule.subset_span hp)
  let V := (Fintype.linearCombination (Alg K) fun i ↦ pderiv i G).ker
  have dv : effective G+finrank (Alg K) V=9 := (vertex_kernel_rank G).2
  have large : 8≤effective G := (effective_baseChange (E:=(Alg K)) F).symm ▸ eff
  have smaller : finrank (Alg K) V<finrank (Alg K) A := by omega
  obtain ⟨a,ha,miss⟩ := Set.not_subset.mp (show ¬A≤V from fun h ↦ smaller.not_ge (Submodule.finrank_mono h))
  have av : a∉vertex G := fun h ↦ miss h
  have tr := geometry.1 a ha
  have origin : 0∈Z := by
    obtain ⟨z,hz⟩ := Set.ne_empty_iff_nonempty.mp (show Z≠∅ from fun e ↦ comp.2.1.ne_top (e ▸ vanishingIdeal_empty))
    simpa using comp.1.2 0 z hz
  have atA : a∈Z := by simpa using tr 0 origin
  have grad (p : Vec (Alg K) 9) (hz : p∈Z) : gradientAt G p=0 := funext (comp.2.2.1 hz).2
  have ann : H≤(hessian G a).mulVecLin.ker := by
    apply Submodule.span_le.mpr
    intro z hz
    have eq := cubicGradient_add hom z a
    rw [grad _ (tr z hz),grad _ hz,grad _ atA,zero_add,add_zero,cubicHessian_mul_swap hom] at eq
    exact eq.symm
  have act (x : Vec (Alg K) 9) (off : x∉H) : eval x (polar G a)≠0 := by
    have nz := hyperplaneSection_transverseMixed (F:=G) hom (H:=H) rfl ds comp.2.2.1 origin tr av off
    rw [cubicMixedPolar_matrix] at nz
    have diag := (quadricHessian_spec (cubicPolar_homogeneous hom a)).2.2 x
    exact fun eq ↦ nz (diag.trans (by rw [eq,mul_zero]))
  obtain ⟨D,linear,nd,van⟩ := linearForm_on_proper_subspace H (fun h ↦ by rw [h,finrank_top,finrank_fin_fun] at ds; omega)
  have legit : D∉Ideal.span {G} := by
    intro mem
    have le := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp mem) nd
    rw [hom.totalDegree geo.2.ne_zero,linear.totalDegree nd] at le; omega
  have aq := A.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at aq
  let e := (finBasisOfFinrankEq (Alg K) (Vec (Alg K) 9 ⧸ A) (show finrank (Alg K) (Vec (Alg K) 9 ⧸ A)=7 by omega)).equivFun
  let N := e.toLinearMap.comp A.mkQ
  have ker : N.ker=A := by
    ext v
    change e (A.mkQ v)=0 ↔ v∈A
    rw [e.map_eq_zero_iff]; exact Submodule.Quotient.mk_eq_zero A
  let P (i : Fin 7) := functionalPolynomial ((LinearMap.proj i).comp N)
  have val (i : Fin 7) (p : Vec (Alg K) 9) : eval p (P i)=N p i := eval_functionalPolynomial ..
  have fibre (i : Fin 7) (p : Vec (Alg K) 9) (sp : p∈singularCone G) (openP : eval p (P i)≠0) :
      dimAtMost {x | hessian G p *ᵥ x=0 ∧ eval x G=0 ∧ eval x D≠0} 5 := by
    have off : p∉A := fun h ↦ openP ((val ..).trans (congrFun (LinearMap.mem_ker.mp (ker.symm ▸ h)) i))
    have kill : hessian G p *ᵥ a=0 := (cubicHessian_mul_swap hom ..).trans (ann (allSing sp))
    exact sevenfold_hyperplaneKernel_fibre van act kill
      (sevenfold_hyperplanePolar_rank hom comp.2.1 comp.2.2.1 rfl (allSing sp) off)
  choose Y dimY smallKernel using fun i ↦ sevenfold_hyperplaneKernel_exception
    (dimAtMost_of_affineDim_le _ (d:=5) sing.le) (fibre i)
  obtain ⟨x,avoid,dx,onF,_,L,dl,contact⟩ := sevenfold_linearContact_onOpen hom geo.2
    (dimAtMost_of_affineDim_le _ (sing.le.trans (by decide : (5:WithBot ℕ∞)≤7))) low
    (⋃ i,Y i) (dimAtMost_iUnion_fin Y dimY) D legit
  have out : x∉H := fun h ↦ dx (van x h)
  let I (i : Fin 7) := {p∈singularCone G | hessian G p *ᵥ x=0 ∧ eval p (P i)≠0}
  have di (i) : dimAtMost (I i) 2 := smallKernel i x (fun h ↦ avoid (Set.mem_iUnion.mpr ⟨i,h⟩)) onF dx
  have smallA : dimAtMost (A:Set (Vec (Alg K) 9)) 2 := dimAtMost_of_affineDim_le _ (by rw [subspace_affineDim,da])
  have grab := hyperplaneContact_kernel hom allSing (a:=a) ha (act x out) out contact
  have inside : ((L ⊓ H : Submodule (Alg K) (Vec (Alg K) 9)):Set _)⊆(A:Set (Vec (Alg K) 9)) ∪ ⋃ i,I i := by
    intro p hp
    by_cases am : p∈A
    · exact Or.inl am
    obtain ⟨i,hit⟩ := Function.ne_iff.mp (show N p≠0 from fun h ↦ am (ker ▸ show p∈N.ker from h))
    exact Or.inr (Set.mem_iUnion.mpr ⟨i,(grab hp).1,(cubicHessian_mul_swap hom ..).trans (grab hp).2,(val ..).trans_ne hit⟩)
  have bound := (affineDim_mono inside).trans (affineDim_le_of_dimAtMost (d:=2) (dimAtMost_union smallA (dimAtMost_iUnion_fin I di)))
  rw [subspace_affineDim] at bound
  have le : finrank (Alg K) (L ⊓ H : Submodule (Alg K) (Vec (Alg K) 9))≤2 := by exact_mod_cast bound
  have ranks := Submodule.finrank_sup_add_finrank_inf_eq L H
  have cap := (Submodule.finrank_le (L ⊔ H)).trans_eq (finrank_fin_fun (Alg K))
  omega

end DimensionGrowth
