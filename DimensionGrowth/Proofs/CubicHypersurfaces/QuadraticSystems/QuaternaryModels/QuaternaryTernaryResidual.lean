/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryOutputAlternatives
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernarySquareModel
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankTwoScalarSum

/-! The smaller-image case of the endpoint incidence estimates for quadratic outputs. The residual
normal form and the tangent shear are defined over the field of the original presentation. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k]

private theorem cubic_radicalSection (G : Poly k 4) (hom : G.IsHomogeneous 3)
    (L : Vec k 4 →ₗ[k] Vec k 3) (E : Vec k 3 →ₗ[k] Vec k 4) (split : ∀ u,L (E u)=u)
    (v : Vec k 4) (kernel : L v=0) :
    ∃ U : Vec k 3 →ₗ[k] Vec k 4, (∀ u,L (U u)=u) ∧
      (eval v G≠0 → ∀ u, dot (gradientAt G v) (U u)=0) := by
  by_cases zero : eval v G=0
  · exact ⟨E,split,fun h ↦ (h zero).elim⟩
  let g := dotProductEquiv k (Fin 4) (gradientAt G v)
  have euler : g v=3*eval v G := by
    change gradientAt G v ⬝ᵥ v=_
    rw [dotProduct_comm]
    simpa only [gradientAt,dotProduct,map_sum,map_mul,eval_X,map_nsmul,nsmul_eq_mul,
      Nat.cast_ofNat,map_ofNat] using congrArg (eval v) hom.sum_X_mul_pderiv
  have nz : g v≠0 := euler ▸ mul_ne_zero (by norm_num) zero
  let U := E-((g v)⁻¹ • (g.comp E)).smulRight v
  refine ⟨U,fun u ↦ ?_,fun _ u ↦ ?_⟩
  · change L (E u-((g v)⁻¹*g (E u)) • v)=u
    rw [map_sub,map_smul,split,kernel,smul_zero,sub_zero]
  · change g (E u-((g v)⁻¹*g (E u)) • v)=0
    rw [map_sub,map_smul,smul_eq_mul]
    field_simp
    ring

/-- A non-generically-finite system admits coordinates `(u,z)` on its
four normal variables with `u` ternary. When the cubic is nonzero on
the common radical vector, the ternary section is chosen tangent to
the corresponding level of the cubic. -/
theorem sixQuaternary_radicalFrame (M : NormalForms k 4 6) (small : ¬M.genericallyFinite) :
    ∃ (J : (Vec k 3 × k) ≃ₗ[k] Vec k 4) (T : Vec k 6 ≃ₗ[k] Vec k 6),
      (∀ u z,T (M.mapValue (J (u,z)))=sixTernarySquare u) ∧
      (eval (J (0,1)) M.residual≠0 → ∀ u,dot (gradientAt M.residual (J (0,1))) (J (u,0))=0) := by
  obtain ⟨L,E,T,split,square⟩ := (sixQuaternary_not_genericallyFinite_iff M).mp small
  have onto : Function.Surjective L := fun u ↦ ⟨E u,split u⟩
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  obtain ⟨v,_,spans⟩ := finrank_eq_one_iff'.mp (show finrank k L.ker=1 by omega)
  have kv := LinearMap.mem_ker.mp v.property
  obtain ⟨U,right,tangent⟩ := cubic_radicalSection M.residual M.cubic L E split v.val kv
  let P := U.coprod ((LinearMap.id : k →ₗ[k] k).smulRight v.val)
  have sur : Function.Surjective P := by
    intro t
    have mem : t-U (L t)∈L.ker := by rw [LinearMap.mem_ker,map_sub,right,sub_self]
    obtain ⟨z,eq⟩ := spans ⟨_,mem⟩
    have eq' : z • v.val=t-U (L t) := congrArg Subtype.val eq
    exact ⟨(L t,z),by change U (L t)+z • v.val=t; rw [eq']; abel⟩
  have dims : finrank k (Vec k 3 × k)=finrank k (Vec k 4) := by simp [finrank_prod]
  let J := LinearEquiv.ofBijective P ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr sur,sur⟩
  have val (u z) : J (u,z)=U u+z • v.val := rfl
  refine ⟨J,T,fun u z ↦ ?_,?_⟩
  · rw [square,val,map_add,map_smul,right,kv,smul_zero,add_zero]
  · simpa only [val,map_zero,one_smul,zero_add,zero_smul,add_zero] using tangent

private theorem cubic_squareShear (G : Poly k 4) (hom : G.IsHomogeneous 3)
    (E : Vec k 3 →ₗ[k] Vec k 4) (v : Vec k 4) :
    ∃ S : (Vec k 3 × k) →ₗ[k] Vec k 6, ∀ u z,
      eval (E u+z • v) G=dot (S (u,z)) (sixTernarySquare u)+
        eval v G*z^3+z^2*dot (gradientAt G v) (E u) := by
  let Q := squareNormalForms k
  let N := {Q with residual:=linearPullback E G,cubic:=homogeneous_linearPullback E hom}
  obtain ⟨A,absorb⟩ := sixTernary_absorbCubic N
  have sq (u) : Q.mapValue u=sixTernarySquare u := funext (square_eval u)
  have cub (u) : eval (E u) G=dot (A u) (sixTernarySquare u) := by
    simpa only [N,eval_linearPullback,show N.mapValue u=Q.mapValue u from rfl,sq] using absorb u
  let q : homogeneousSubmodule (Fin 3) k 2 :=
    ⟨linearPullback E (polar G v),homogeneous_linearPullback E (cubicPolar_homogeneous hom v)⟩
  let c := (sixQuadricsEquiv Q).symm q
  have quadric (u) : eval (E u) (polar G v)=dot c (sixTernarySquare u) := by
    have read := combination_eval Q c u
    rw [show sixQuadricsEquiv Q c=q from (sixQuadricsEquiv Q).apply_symm_apply _,sq] at read
    exact (eval_linearPullback E u (polar G v)).symm.trans read
  let S := A.coprod ((LinearMap.id : k →ₗ[k] k).smulRight c)
  refine ⟨S,fun u z ↦ ?_⟩
  have scale : polar G (z • v)=z • polar G v :=
    (Fintype.linearCombination k fun i ↦ pderiv i G).map_smul z v
  have swap : eval v (polar G (E u))=dot (gradientAt G v) (E u) :=
    (eval_polar_eq_dot_gradient ..).trans (dotProduct_comm ..)
  rw [cubic_add_polars hom,hom.eval_smul,scale,smul_eq_C_mul,map_mul,eval_C,
    (cubicPolar_homogeneous hom (E u)).eval_smul,cub,quadric,swap]
  change _=(A u+z • c) ⬝ᵥ sixTernarySquare u+_+_
  rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
  simp only [dot,dotProduct]
  ring

/-- This is a presentation in the original ambient space, including any
vertex variables. The residual is either a nonzero scalar cube or
`z² ell(u)`, with the zero linear form allowed. -/
theorem sixQuaternary_smallImage_residual {n : ℕ} {F : Poly k n} (M : NormalForms k 4 6)
    (model : M.hasModel F) (small : ¬M.genericallyFinite) :
    ∃ (v : Vec k 4) (ell : Vec k 3 →ₗ[k] k), v≠0 ∧ M.mapValue v=0 ∧
      (eval v M.residual≠0 → ell=0) ∧ (gradientAt M.residual v=0 → ell=0) ∧
      presents F (fun b : Vec k 6 × (Vec k 3 × k) ↦ dot b.1 (sixTernarySquare b.2.1)+
        eval v M.residual*b.2.2^3+b.2.2^2*ell b.2.1) := by
  obtain ⟨J,T,square,tangent⟩ := sixQuaternary_radicalFrame M small
  let v := J (0,1)
  let E := J.toLinearMap.comp (LinearMap.inl k (Vec k 3) k)
  let ell := (dotProductEquiv k _ (gradientAt M.residual v)).comp E
  let D := rankTwoDualFrame T
  obtain ⟨S,shear⟩ := cubic_squareShear M.residual M.cubic E v
  have frame (u : Vec k 3) (z : k) : J (u,z)=E u+z • v := by
    have eq : (u,z)=(u,0)+z • ((0,1) : Vec k 3 × k) := by ext <;> simp
    rw [eq,map_add,map_smul]
    rfl
  have nv : v≠0 := fun h ↦ one_ne_zero (congrArg Prod.snd (J.map_eq_zero_iff.mp h))
  have output : M.mapValue v=0 := by
    apply T.injective
    rw [map_zero,square]
    ext i
    fin_cases i <;> simp [sixTernarySquare]
  refine ⟨v,ell,nv,output,fun h ↦ LinearMap.ext (tangent h),fun h ↦ ?_,?_⟩
  · apply LinearMap.ext
    intro u
    change gradientAt M.residual v ⬝ᵥ E u=0
    rw [h,zero_dotProduct]
  obtain ⟨L,onto,values⟩ := model
  let N := J.symm.toLinearMap.comp (LinearMap.snd k (Vec k 6) (Vec k 4))
  let U := ((D.toLinearMap.comp (LinearMap.fst k (Vec k 6) (Vec k 4)))+S.comp N).prod N
  refine ⟨U.comp L,?_,fun x ↦ ?_⟩
  · refine (show Function.Surjective U from ?_).comp onto
    rintro ⟨a,b⟩
    refine ⟨(D.symm (a-S b),J b),?_⟩
    change (D (D.symm (a-S b))+S (J.symm (J b)),J.symm (J b))=(a,b)
    simp
  let b := J.symm (L x).2
  have original : J (b.1,b.2)=(L x).2 := J.apply_symm_apply _
  have residual : eval (L x).2 M.residual=dot (S b) (sixTernarySquare b.1)+
      eval v M.residual*b.2^3+b.2^2*ell b.1 := by
    rw [←original,frame]
    exact shear b.1 b.2
  have out : T (M.mapValue (L x).2)=sixTernarySquare b.1 := original ▸ square b.1 b.2
  have paired : dot (D (L x).1) (sixTernarySquare b.1)=dot (L x).1 (M.mapValue (L x).2) := by
    rw [←out]
    exact rankTwoDualFrame_pair T _ _
  rw [values]
  change dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual=
    dot (D (L x).1+S b) (sixTernarySquare b.1)+eval v M.residual*b.2^3+b.2^2*ell b.1
  rw [residual,show dot (D (L x).1+S b) (sixTernarySquare b.1)=
    dot (D (L x).1) (sixTernarySquare b.1)+dot (S b) (sixTernarySquare b.1) from add_dotProduct ..,paired]
  abel

/-- All zero-output vectors are on the same rational normal line. -/
theorem sixQuaternary_smallImage_baseLine (M : NormalForms k 4 6) (small : ¬M.genericallyFinite)
    {v w : Vec k 4} (nv : v≠0) (hv : M.mapValue v=0) (hw : M.mapValue w=0) :
    ∃ s : k,s • v=w := by
  obtain ⟨J,T,out,_⟩ := sixQuaternary_radicalFrame M small
  have axis (t : Vec k 4) (ht : M.mapValue t=0) : t=(J.symm t).2 • J (0,1) := by
    let b := J.symm t
    have orig : J (b.1,b.2)=t := J.apply_symm_apply t
    have sq : sixTernarySquare b.1=0 := by rw [←out b.1 b.2,orig,ht,map_zero]
    have fst : b.1=0 := by
      funext i
      fin_cases i
      · exact mul_self_eq_zero.mp (congrFun sq 0)
      · exact mul_self_eq_zero.mp (congrFun sq 3)
      · exact mul_self_eq_zero.mp (congrFun sq 5)
    rw [←J.map_smul]
    apply J.symm.injective
    rw [J.symm_apply_apply]
    exact Prod.ext (by simpa only [Prod.smul_fst,smul_zero] using fst)
      (by simp only [Prod.smul_snd,smul_eq_mul,mul_one])
  let a := (J.symm v).2
  let b := (J.symm w).2
  have ev : v=a • J (0,1) := axis v hv
  have ew : w=b • J (0,1) := axis w hw
  have na : a≠0 := fun h ↦ nv (ev.trans (by rw [h,zero_smul]))
  refine ⟨b/a,?_⟩
  calc
    (b/a) • v=(b/a) • (a • J (0,1)) := congrArg ((b/a) • ·) ev
    _=b • J (0,1) := by rw [smul_smul,div_mul_cancel₀ _ na]
    _=w := ew.symm

omit [CharZero k] in
private theorem ternaryModel_of_unusedCoordinate {n : ℕ} {F : Poly k n}
    (model : presents F (fun b : Vec k 6 × (Vec k 3 × k) ↦ dot b.1 (sixTernarySquare b.2.1))) :
    ∃ N : NormalForms k 3 6,N.hasModel F := by
  obtain ⟨L,onto,form⟩ := model
  let P := (LinearMap.fst k (Vec k 6) (Vec k 3 × k)).prod
    ((LinearMap.fst k (Vec k 3) k).comp (LinearMap.snd k (Vec k 6) (Vec k 3 × k)))
  have sur : Function.Surjective P := fun ⟨a,u⟩ ↦ ⟨(a,u,0),rfl⟩
  refine ⟨squareNormalForms k,P.comp L,sur.comp onto,fun x ↦ ?_⟩
  change eval x F=dot (L x).1 ((squareNormalForms k).mapValue (L x).2.1)+eval (L x).2.1 0
  rw [map_zero,add_zero,show (squareNormalForms k).mapValue (L x).2.1=sixTernarySquare (L x).2.1 from
    funext (square_eval _)]
  exact form x

/-- A pointwise test at a single nonzero zero-output vector suffices to
descend the cubic to nine coordinates over the field of presentation. -/
theorem sixQuaternary_singularResidual_ternary {n : ℕ} {F : Poly k n} (M : NormalForms k 4 6)
    (model : M.hasModel F) (small : ¬M.genericallyFinite) {p : Vec k 4}
    (np : p≠0) (hp : M.mapValue p=0) (sing : p∈singularCone M.residual) :
    ∃ N : NormalForms k 3 6,N.hasModel F := by
  obtain ⟨v,ell,_,base,_,kill,frame⟩ := sixQuaternary_smallImage_residual M model small
  obtain ⟨s,eq⟩ := sixQuaternary_smallImage_baseLine M small np hp base
  have value : eval v M.residual=0 := by rw [←eq,M.cubic.eval_smul,sing.1,mul_zero]
  have grad : gradientAt M.residual v=0 := by
    funext i
    change eval v (pderiv i M.residual)=0
    rw [←eq,(show (pderiv i M.residual).IsHomogeneous 2 from M.cubic.pderiv).eval_smul,sing.2 i,mul_zero]
  apply ternaryModel_of_unusedCoordinate
  simpa only [value,zero_mul,add_zero,kill grad,LinearMap.zero_apply,mul_zero] using frame

/-- The two nonzero residual models which require a ten-variable estimate. -/
@[expose] def quaternaryTernaryActiveResidual {n : ℕ} (F : Poly k n) : Prop :=
  (∃ c : k,c≠0 ∧ presents F (fun b : Vec k 6 × (Vec k 3 × k) ↦
    dot b.1 (sixTernarySquare b.2.1)+c*b.2.2^3)) ∨
  (∃ ell : Vec k 3 →ₗ[k] k,ell≠0 ∧ presents F (fun b : Vec k 6 × (Vec k 3 × k) ↦
    dot b.1 (sixTernarySquare b.2.1)+b.2.2^2*ell b.2.1))

/-- This separates the nine-variable branch and the two active models
for every smaller-image cubic over its actual ground field. -/
theorem sixQuaternary_smallImage_cases {n : ℕ} {F : Poly k n} (M : NormalForms k 4 6)
    (model : M.hasModel F) (small : ¬M.genericallyFinite) :
    (∃ N : NormalForms k 3 6,N.hasModel F) ∨ quaternaryTernaryActiveResidual F := by
  obtain ⟨v,ell,_,_,cube,_,frame⟩ := sixQuaternary_smallImage_residual M model small
  by_cases c : eval v M.residual=0
  · by_cases lin : ell=0
    · apply Or.inl (ternaryModel_of_unusedCoordinate ?_)
      simpa only [c,zero_mul,add_zero,lin,LinearMap.zero_apply,mul_zero] using frame
    · exact Or.inr (Or.inr ⟨ell,lin,by simpa only [c,zero_mul,add_zero] using frame⟩)
  · exact Or.inr (Or.inl ⟨_,c,by simpa only [cube c,LinearMap.zero_apply,mul_zero,add_zero] using frame⟩)

end DimensionGrowth
