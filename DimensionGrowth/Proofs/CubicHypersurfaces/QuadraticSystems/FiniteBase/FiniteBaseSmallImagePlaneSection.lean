/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryOutputAlternatives
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalPlaneImage
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalImageRank
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricGeometry
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.Funext

/-! A plane section avoiding every geometric base point while remaining
dominant onto the full small image. The hyperplane through a regular source
point is chosen to miss the tangent kernel and all finitely many base rays. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.NormalForms
variable {k : Type} [Field k] [CharZero k] {f : ℕ}

private theorem avoidingFunctional (z : Vec k 4) (v : Vec k 4) (T : Set (Point k 4))
    (finite : T.Finite) (off : v∉k ∙ z) (base : ∀ x∈T,x.rep∉k ∙ z) :
    ∃ l : Module.Dual k (Vec k 4),l z=0 ∧ l v≠0 ∧ ∀ x∈T,l x.rep≠0 := by
  let _ := finite.fintype
  let w : Option ↥T → Vec k 4 := fun i ↦ i.elim v (fun x ↦ x.val.rep)
  let Z := k ∙ z
  let V := Z.dualAnnihilator
  let L (i : Option ↥T) := ((Module.Dual.eval k _ (w i)).comp V.subtype).ker
  have proper (i) : L i≠⊤ := by
    have nz : w i∉Z := by cases i with | none => exact off | some x => exact base x.val x.property
    obtain ⟨g,ng,dead⟩ := Submodule.exists_dual_map_eq_bot_of_notMem nz inferInstance
    have member : g∈V := ((Submodule.mem_dualAnnihilator (W:=Z) g).mpr (fun x hx ↦ by
      have hx' := Submodule.mem_map_of_mem (f:=g) hx
      rwa [dead,Submodule.mem_bot] at hx'))
    intro eq
    have kill : (⟨g,member⟩:V)∈L i := eq ▸ Submodule.mem_top
    exact ng kill
  obtain ⟨l,avoid⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (K:=k) (M:=V) (ι:=Option ↥T) L proper
  exact ⟨l.val,((Submodule.mem_dualAnnihilator (W:=Z) l.val).mp l.property) z (Submodule.mem_span_singleton_self z),
    avoid none,fun x hx ↦ avoid (some ⟨x,hx⟩)⟩

/-- The same base-free ternary section gives all image equations of the
original system over the actual characteristic-zero coefficient field. -/
theorem finiteBase_dominantPlane (M : NormalForms k 4 f) (four : 4≤f) (finite : M.base.Finite)
    (small : ¬M.genericallyFinite) :
    ∃ (E : Vec k 3 →ₗ[k] Vec k 4) (T : NormalForms k 3 f), Function.Injective E ∧ T.base=∅ ∧
      (∀ i,T.outputs i=linearPullback E (M.outputs i)) ∧
      ∀ P : Poly k f,aeval T.outputs P=0 ↔ aeval M.outputs P=0 := by
  have upper (y) : (jacobian M.outputs y).rank≤3 := by
    by_contra! big
    exact small (normalForms_genericallyFinite_of_rank M ⟨y,by omega⟩)
  obtain ⟨P,np,test⟩ := fourQuadrics_genericJacobian M.outputs M.quadratic M.independent four
  let j : Fin f := ⟨0,by omega⟩
  obtain ⟨z,good⟩ : ∃ z : Vec k 4,eval z (P*M.outputs j)≠0 := by
    by_contra! van
    exact mul_ne_zero np (M.independent.ne_zero j) (MvPolynomial.funext fun z ↦ (van z).trans (map_zero _).symm)
  rw [map_mul] at good
  let A := (jacobian M.outputs z).mulVecLin
  have rank : (jacobian M.outputs z).rank=3 := (upper z).antisymm (test z (left_ne_zero_of_mul good))
  have dim := A.finrank_range_add_finrank_ker
  rw [show finrank k A.range=3 from (finrank_range_mulVecLin _).trans rank,finrank_fin_fun] at dim
  obtain ⟨v,nv,span⟩ := finrank_eq_one_iff'.mp (show finrank k A.ker=1 by omega)
  have nonzero : v.val≠0 := fun h ↦ nv (Subtype.ext h)
  have baseZ : M.mapValue z≠0 := fun h ↦ right_ne_zero_of_mul good (congrFun h j)
  have live : A z≠0 := by
    intro zero
    have row := congrFun zero j
    have euler := congrArg (eval z) (M.quadratic j).sum_X_mul_pderiv
    simp only [map_sum,map_mul,eval_X,two_nsmul,map_add] at euler
    change ∑ i,eval z (pderiv i (M.outputs j))*z i=0 at row
    have twice : 2*eval z (M.outputs j)=0 := by rw [two_mul,←euler];simpa only [mul_comm] using row
    exact right_ne_zero_of_mul good ((mul_eq_zero.mp twice).resolve_left (by norm_num))
  have off : v.val∉k ∙ z := by
    rintro hv
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hv
    have dead := LinearMap.mem_ker.mp v.property
    rw [←ha,map_smul] at dead
    exact nonzero (ha.symm.trans (by rw [(smul_eq_zero.mp dead).resolve_right live,zero_smul]))
  obtain ⟨l,lz,lv,avoid⟩ := avoidingFunctional z v M.base finite off (by
    rintro x hx mem
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp mem
    have na : a≠0 := fun eq ↦ x.rep_ne_zero (by simpa only [eq,zero_smul] using ha.symm)
    have base : M.mapValue x.rep=0 := hx
    rw [←ha,M.quadraticValue_scale] at base
    exact (smul_ne_zero (pow_ne_zero 2 na) baseZ) base)
  have nl : l≠0 := fun eq ↦ lv (by rw [eq,LinearMap.zero_apply])
  have width := Module.Dual.finrank_ker_add_one_of_ne_zero nl
  rw [finrank_fin_fun] at width
  let U := (finBasisOfFinrankEq k l.ker (by omega : finrank k l.ker=3)).equivFun.symm
  let E := l.ker.subtype.comp U.toLinearMap
  have rng : E.range=l.ker := by rw [show E=l.ker.subtype.comp U.toLinearMap from rfl,LinearMap.range_comp,U.range,Submodule.map_top,Submodule.range_subtype]
  obtain ⟨u,hu⟩ := rng.symm ▸ (show z∈l.ker from lz)
  have inj : Function.Injective E := l.ker.subtype_injective.comp U.injective
  have faithful : Function.Injective (A.comp E) := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro x hx
    obtain ⟨a,ha⟩ := span ⟨E x,hx⟩
    have hv : a • v.val=E x := congrArg Subtype.val ha
    have lx : l (E x)=0 := LinearMap.mem_ker.mp (rng ▸ LinearMap.mem_range_self E x)
    rw [←hv,map_smul,smul_eq_mul] at lx
    exact inj (hv.symm.trans (by rw [(mul_eq_zero.mp lx).resolve_right lv,zero_smul,E.map_zero]))))
  let Q (i) := linearPullback E (M.outputs i)
  have full : (jacobian Q u).rank=3 := by
    have eq : jacobian Q u=jacobian M.outputs z*E.toMatrix' := by
      ext i m
      rw [←hu];exact gradientAt_linearPullback E (M.outputs i) u m
    rw [eq,←finrank_range_mulVecLin,Matrix.mulVecLin_mul,LinearMap.mulVecLin_toMatrix',
      LinearMap.finrank_range_of_inj faithful,finrank_fin_fun]
  obtain ⟨_,ind,ident⟩ := quaternaryNormal_fullRankPlane M upper E u full.ge
  let T : NormalForms k 3 f := ⟨Q,fun i ↦ homogeneous_linearPullback E (M.quadratic i),ind,0,isHomogeneous_zero _ _ _⟩
  refine ⟨E,T,inj,Set.eq_empty_iff_forall_notMem.mpr ?_,fun _ ↦ rfl,ident⟩
  intro y hy
  have nz : E y.rep≠0 := fun h ↦ y.rep_ne_zero (inj (h.trans E.map_zero.symm))
  let x := Projectivization.mk k (E y.rep) nz
  obtain ⟨c,hc⟩ := Projectivization.exists_smul_eq_mk_rep k (E y.rep) nz
  have base : M.mapValue (E y.rep)=0 := funext fun i ↦
    (eval_linearPullback E y.rep (M.outputs i)).symm.trans (congrFun (show T.mapValue y.rep=0 from hy) i)
  have rep : (c:k) • E y.rep=x.rep := hc
  have member : x∈M.base := by change M.mapValue x.rep=0;rw [←rep,M.quadraticValue_scale,base,smul_zero]
  apply avoid x member
  rw [←rep,map_smul,show l (E y.rep)=0 from LinearMap.mem_ker.mp (rng ▸ LinearMap.mem_range_self E y.rep),smul_zero]

end DimensionGrowth.NormalForms
