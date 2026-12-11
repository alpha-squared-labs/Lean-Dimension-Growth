/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedOpen
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSkewLineModel

/-! On a nonzero surface fibre the two possible deletion hyperplanes
are intrinsic. The first is the low Jacobian-rank locus. If an exterior
base point exists the second is the span of the entire zero fibre. -/
public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]

omit [IsAlgClosed k] [NeZero (2:k)] in
private theorem baseSpan (M : NormalForms k 4 4) (U : Submodule k (Vec k 4))
    (line : linearPoints U⊆M.base) (p : Point k 4) (outside : p∈M.base \ linearPoints U)
    (unique : (M.base \ linearPoints U).Subsingleton) :
    span k (M.fiber 0)=U ⊔ k ∙ p.rep := by
  refine le_antisymm (span_le.mpr ?_) (sup_le ?_ ?_)
  · intro x hx
    by_cases inside : x∈U
    · exact mem_sup_left inside
    obtain ⟨q,hq,ray⟩ := outsideRay M U inside hx
    rw [unique hq outside,Projectivization.submodule_eq] at ray
    exact mem_sup_right ray
  · exact fun x hx ↦ subset_span (quaternaryBaseLine_values M U line _ hx)
  · exact (span_singleton_le_iff_mem ..).mpr (subset_span outside.1)

/-- The complement of the two indicated hyperplanes has finite fibres
over every output. For the single line the second hyperplane is the
first one again. -/
theorem contractedMaskGeometry (M : NormalForms k 4 4) (gen : M.genericallyFinite)
    (U : Submodule k (Vec k 4)) (two : finrank k U=2) (line : linearPoints U⊆M.base)
    (fin : (M.base \ linearPoints U).Finite) (y : Vec k 4) (ny : y≠0) (surface : 2≤affineDim (M.fiber y)) :
    ∃ (J : Vec k 3 →ₗ[k] Vec k 4) (A : Mat k 3) (R : Submodule k (Vec k 4)),Function.Injective J ∧ A.IsSymm ∧
      (∀ i,∃ c : k,∀ x,eval (J x) (M.outputs i)=c*quad A x) ∧ U≤J.range ∧ U≤R ∧
      finrank k R=3 ∧ (R=J.range ∧ ¬(M.base \ linearPoints U).Nonempty ∨ R=span k (M.fiber 0)) ∧
      (∃ v : Vec k 3,v≠0 ∧ A=vecMulVec v v ∧ ∀ x,J x∈U ↔ v ⬝ᵥ x=0) ∧
      (∀ w,w∈J.range ↔ (jacobian M.outputs w).rank≤2) ∧
      ∀ w : Vec k 4,{z : Vec k 4 | z∉J.range ∧ z∉R ∧ M.mapValue z=w}.Finite := by
  obtain ⟨J,v,e,N,inj,subJ,nv,ker,marked,roots,values,intrinsic,only⟩ :=
    contractedProjection M U two line fin y ny surface
  let A := vecMulVec v v
  have sym : A.IsSymm := IsSymm.ext fun _ _ ↦ mul_comm ..
  have plane (i) : ∃ c : k,∀ x,eval (J x) (M.outputs i)=c*quad A x := by
    refine ⟨N i 0,fun x ↦ ?_⟩
    have h := congrFun (values (Fin.cons 0 x)) i
    rw [marked] at h
    change eval (J x) (M.outputs i)=_ at h
    simpa [planeConicFiveValues,mulVec,dotProduct,Fin.sum_univ_succ] using h
  have rankJ : finrank k J.range=3 := (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun ..)
  have raw (z : Vec k 4) : e z∈J.range ↔ z 0=0 := by
    constructor
    · rintro ⟨x,h⟩
      exact (congrFun (e.injective ((marked x).trans h)) 0).symm
    · intro zero
      exact ⟨Fin.tail z,(marked _).symm.trans (congrArg e (zero ▸ Fin.cons_self_tail z))⟩
  by_cases extra : (M.base \ linearPoints U).Nonempty
  · obtain ⟨p,hp⟩ := extra
    let t := e.symm p.rep
    have et : e t=p.rep := e.apply_symm_apply _
    have nz : t 0≠0 := fun z ↦ hp.2 (only _ (et ▸ (raw t).mpr z) hp.1)
    have R := baseSpan M U line p hp (contractedExterior_unique M U two line fin y ny surface)
    let V := span k (M.fiber 0)
    have du : finrank k V=3 := by rw [show V=U ⊔ k ∙ p.rep from R,finrank_sup_span_singleton (show p.rep∉U from hp.2),two]
    let d := planeConicFiveValues A t
    have nd : d≠0 := fun h ↦ mul_ne_zero nz nz (congrFun h 1)
    have kd : k ∙ d=N.mulVecLin.ker := Submodule.eq_of_le_of_finrank_eq
      ((span_singleton_le_iff_mem ..).mpr (show N.mulVecLin d=0 from (values t).symm.trans (et.symm ▸ hp.1)))
      ((finrank_span_singleton nd).trans ker.symm)
    refine ⟨J,A,V,inj,sym,plane,subJ,(by change U ≤ span k (M.fiber 0);rw [R];exact le_sup_left),du,Or.inr rfl,⟨v,nv,rfl,roots⟩,intrinsic,fun w ↦ ?_⟩
    apply ((contractedExteriorLevel M v e N values t kd.symm w).image e).subset
    rintro z ⟨out,notV,level⟩
    let x := e.symm z
    have ex : e x=z := e.apply_symm_apply _
    refine ⟨x,⟨fun a ↦ out (ex ▸ (raw x).mpr a),?_,ex.symm ▸ level⟩,ex⟩
    intro aligned
    let c := x 0/t 0
    let b := x-c • t
    have cb : c*t 0=x 0 := div_mul_cancel₀ _ nz
    have b₀ : b 0=0 := sub_eq_zero.mpr cb.symm
    have lx : v ⬝ᵥ Fin.tail b=0 := by
      change v ⬝ᵥ (Fin.tail x-c • Fin.tail t)=0
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_eq_zero]
      apply mul_left_cancel₀ nz
      calc _ = x 0*(v ⬝ᵥ Fin.tail t) := aligned
           _ = t 0*(c*(v ⬝ᵥ Fin.tail t)) := by rw [←cb];ring
    have eb : e b=J (Fin.tail b) := ((congrArg e (b₀ ▸ Fin.cons_self_tail b)).symm.trans (marked _))
    have bu : e b∈U := eb ▸ (roots _).mpr lx
    apply notV
    change z∈span k (M.fiber 0)
    rw [R,←ex,show x=b+c • t from (sub_add_cancel ..).symm,map_add,map_smul,et]
    exact add_mem_sup bu (smul_mem _ _ (mem_span_singleton_self p.rep))
  · obtain ⟨d,nd,sp⟩ := finrank_eq_one_iff'.mp ker
    have kd : N.mulVecLin.ker=k ∙ d.val := le_antisymm (fun u hu ↦ by
      obtain ⟨a,eq⟩ := sp ⟨u,hu⟩
      exact mem_span_singleton.mpr ⟨a,congrArg Subtype.val eq⟩) ((span_singleton_le_iff_mem ..).mpr d.property)
    have off (x : Vec k 4) (nx : x 0≠0) (zero : M.mapValue (e x)=0) : False := by
      have out : e x∉U := fun on ↦ nx ((raw x).mp (subJ on))
      obtain ⟨q,hq,_⟩ := outsideRay M U out zero
      exact extra ⟨q,hq⟩
    refine ⟨J,A,J.range,inj,sym,plane,subJ,subJ,rankJ,Or.inl ⟨rfl,extra⟩,⟨v,nv,rfl,roots⟩,intrinsic,fun w ↦ ?_⟩
    apply ((contractedSingleLevel M gen v e N values d.val (fun z ↦ nd (Subtype.ext z)) kd off w).image e).subset
    rintro z ⟨out,_,value⟩
    refine ⟨e.symm z,⟨fun h ↦ out (e.apply_symm_apply z ▸ (raw _).mpr h),?_⟩,e.apply_symm_apply z⟩
    simpa only [e.apply_symm_apply] using value

end DimensionGrowth.LinePoint
