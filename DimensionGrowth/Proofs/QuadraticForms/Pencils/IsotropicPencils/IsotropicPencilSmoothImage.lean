/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.IsotropicPencils.IsotropicPencilConeExclusion
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.IsotropicPencils.IsotropicPencilHessianCount
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.TernaryConic
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanInduction
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import Mathlib.LinearAlgebra.QuadraticForm.AlgClosed
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! An integral quadratic surface in the marked quaternary output
system is smooth. A rank-three equation admits a ternary effective
quotient and hence gives the forbidden Veronese relation. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

private theorem quadric_three_le_effective {P : Poly k 4} (hom : P.IsHomogeneous 2)
    (irr : Irreducible P) : 3≤effective P := by
  let V := (Fintype.linearCombination k (fun i ↦ pderiv i P)).ker
  have dim : effective P+finrank k V=4 := (vertex_kernel_rank P).2
  have proper (W : Submodule k (Vec k 4)) (van : ∀ x∈W,eval x P=0) : finrank k W≤2 := by
    have nt : W≠⊤ := fun eq ↦ irr.ne_zero (MvPolynomial.funext fun x ↦ (van x (eq ▸ trivial)).trans (map_zero _).symm)
    have less := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr nt)
    rw [finrank_top,finrank_fin_fun] at less
    by_contra! high
    have wlt : finrank k W<4 := less
    have wge : 3≤finrank k W := high
    have dimW : finrank k W=3 := Nat.le_antisymm (Nat.le_of_lt_succ wlt) wge
    obtain ⟨L,one,prime,dvd,_⟩ := hyperplaneFactor (n:=3) W dimW P van
    have deg := totalDegree_le_of_dvd_of_isDomain (prime.irreducible.associated_of_dvd irr dvd).symm.dvd prime.ne_zero
    rw [hom.totalDegree irr.ne_zero,one] at deg
    omega
  have origin : eval 0 P=0 := by rw [eval_zero]; exact hom.coeff_eq_zero (d:=0) (by simp)
  have size := proper V (fun x hx ↦ by
    simpa only [one_smul,zero_add,origin] using eval_add_vertex P (show x∈vertex P from hx) 0 1)
  obtain ⟨x,root,outside⟩ : ∃ x : Vec k 4,eval x P=0 ∧ x∉V := by
    by_contra! no
    have incl : Submodule.span k {x : Vec k 4 | eval x P=0}≤V := Submodule.span_le.mpr no
    rw [irreducibleHypersurface_span hom irr (by decide)] at incl
    rw [top_unique incl,finrank_top,finrank_fin_fun] at size
    omega
  let W := V ⊔ k ∙ x
  have bigger : V < W := lt_of_le_of_ne le_sup_left fun eq ↦ outside
    (eq ▸ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x) : x∈W))
  have growth := Submodule.finrank_lt_finrank_of_lt bigger
  have bound := proper W (by
    intro t ht
    obtain ⟨v,hv,z,hz,rfl⟩ := Submodule.mem_sup.mp ht
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [add_comm]
    simpa only [one_smul,hom.eval_smul,root,mul_zero] using eval_add_vertex P (show v∈vertex P from hv) (c • x) 1)
  have arith {e v w : ℕ} (dim : e+v=4) (growth : v<w) (bound : w≤2) : 3≤e := by omega
  exact arith dim growth bound

/-- A rank-three quadratic form over the algebraic closure is the split
ternary determinant after a surjective change of the four variables. -/
theorem rankThreeQuadric_coneCoordinates {P : Poly k 4} (hom : P.IsHomogeneous 2)
    (rank : effective P=3) : ∃ T : Vec k 4 →ₗ[k] Vec k 3,Function.Surjective T ∧
      ∀ y,eval y P=T y 0*T y 2-T y 1^2 := by
  classical
  let : Invertible (2:k) := invertibleOfNonzero (by norm_num)
  obtain ⟨G,L,onto,value⟩ := effective_presentation P rank
  change ∀ x,eval x P=eval (L x) G at value
  obtain ⟨J,inv⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have pull : G=linearPullback J P := MvPolynomial.funext fun y ↦ by
    rw [eval_linearPullback,value,show L (J y)=y from LinearMap.congr_fun inv y]
  have hg : G.IsHomogeneous 2 := pull ▸ homogeneous_linearPullback J hom
  let A := quadricHessian k 3 G
  have full : A.rank=3 := (quadricHessian_rank_effective hg).trans ((surjectiveQuotient_effective L onto value).symm.trans rank)
  have detA : A.det≠0 := (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_surjective_iff_isUnit.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr full)) |>.ne_zero
  let B : Mat k 3 := !![0,0,1; 0,-2,0; 1,0,0]
  obtain ⟨symA,_,diagA⟩ := quadricHessian_spec hg
  have symB : B.IsSymm := Matrix.IsSymm.ext (by intro i j; fin_cases i <;> fin_cases j <;> rfl)
  have detB : B.det≠0 := by norm_num [B,Matrix.det_fin_three]
  have nd (U : Mat k 3) (sym : U.IsSymm) (det : U.det≠0) :
      (QuadraticMap.associated U.toBilin'.toQuadraticMap).SeparatingLeft := by
    rw [show QuadraticMap.associated U.toBilin'.toQuadraticMap=U.toBilin' from
      QuadraticMap.associated_left_inverse _ (Matrix.isSymm_toBilin'_iff_isSymm.mpr sym).eq]
    exact (LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' U det).1
  obtain ⟨e⟩ := QuadraticForm.equivalent_of_isAlgClosed A.toBilin'.toQuadraticMap B.toBilin'.toQuadraticMap
    (nd A symA detA) (nd B symB detB)
  let T := e.toLinearEquiv.toLinearMap.comp L
  refine ⟨T,e.toLinearEquiv.surjective.comp onto,fun y ↦ ?_⟩
  have iso := e.map_app (L y)
  change B.toBilin' (T y) (T y)=A.toBilin' (L y) (L y) at iso
  rw [Matrix.toBilin'_apply',Matrix.toBilin'_apply',show L y ⬝ᵥ A*ᵥ L y=2*eval (L y) G from diagA _,←value] at iso
  simp [B,Matrix.mulVec,dotProduct,Fin.sum_univ_three] at iso
  apply mul_left_cancel₀ (by norm_num : (2:k)≠0)
  linear_combination -iso

/-- On the marked pencil model every irreducible quadratic relation
on the outputs has invertible Hessian. -/
theorem NormalForms.noConeRelation_quadric_smooth (M : NormalForms k 4 4) (exclude : M.noConeRelation)
    {P : Poly k 4} (hom : P.IsHomogeneous 2) (irr : Irreducible P) (rel : aeval M.outputs P=0) :
    (quadricHessian k 4 P).det≠0 := by
  intro singular
  let H := quadricHessian k 4 P
  have cap : H.rank≤4 := H.rank_le_card_height
  have low := quadric_three_le_effective hom irr
  have eq : H.rank=effective P := quadricHessian_rank_effective hom
  have ns : H.rank≠4 := fun max ↦ ((Matrix.isUnit_iff_isUnit_det H).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp (Matrix.mulVec_surjective_iff_rank_eq_card.mpr max))).ne_zero singular
  obtain ⟨T,onto,coordinates⟩ := rankThreeQuadric_coneCoordinates hom (by omega)
  have surM : Function.Surjective T.toMatrix'.mulVec := fun y ↦ by
    obtain ⟨x,hx⟩ := onto y
    exact ⟨x,(T.toMatrix'_mulVec x).trans hx⟩
  have ind : LinearIndependent k T.toMatrix'.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,Matrix.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp surM])
  apply exclude T.toMatrix'.row ind
  apply MvPolynomial.funext
  intro x
  have atx := congrArg (aeval (R:=k) x) rel
  rw [comp_aeval_apply,map_zero] at atx
  have van : eval (M.mapValue x) P=0 := atx
  rw [coordinates,sub_eq_zero] at van
  let Q := Fintype.linearCombination k M.outputs ∘ T.toMatrix'.row
  have read (i) : eval x (Q i)=T (M.mapValue x) i := by
    rw [←T.toMatrix'_mulVec]
    rw [show Q i=∑ j,T.toMatrix' i j • M.outputs j from Fintype.linearCombination_apply ..]
    simp only [map_sum,smul_eq_C_mul,map_mul,eval_C,Matrix.mulVec,dotProduct,NormalForms.mapValue]
  change eval x (Q 0*Q 2)=eval x (Q 1^2)
  simpa only [map_mul,map_pow,read] using van

/-- The remaining normal image is a smooth quadric surface or an
integral cubic surface. -/
@[expose] def NormalForms.baseLineSmoothOrCubic {E : Type} [Field E] (M : NormalForms E 4 4) : Prop :=
  M.hasResidualBaseLine ∧ ¬M.genericallyFinite ∧ (∀ p,(∀ i,p∈vertex (M.outputs i)) → p=0) ∧
    ∃ (d : ℕ) (P : Poly E 4), (d=3 ∨ (d=2 ∧ (quadricHessian E 4 P).det≠0)) ∧
      P.IsHomogeneous d ∧ Irreducible P ∧ RingHom.ker (aeval (R:=E) M.outputs).toRingHom=Ideal.span {P} ∧
      DimDegree (RingHom.ker (aeval (R:=E) M.outputs).toRingHom) 2 d

theorem isotropicPencil_hessian_or_smoothOrCubic {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (geo : geoForm 3 F) (pencil : pencilCase F 6 Pencil.hasIsotropicFour) :
    (∃ x,eval x (geometric F)=0 ∧ 8≤(hessian (geometric F) x).rank) ∨ geomNormal F 4 4 NormalForms.baseLineSmoothOrCubic := by
  obtain ⟨M,model,⟨U,two,van,marked⟩,exclude⟩ := isotropicPencil_geomNormalMarked geo pencil
  by_cases hit : ∃ x,eval x (geometric F)=0 ∧ 8≤(hessian (geometric F) x).rank
  · exact Or.inl hit
  have low (y) : (jacobian M.outputs y).rank≤3 := Nat.le_of_lt_succ
    (lt_of_not_ge (fun rank ↦ hit (quaternaryNormal_fullHessian (geo.1.map _) M model ⟨y,rank⟩)))
  have base (x) (hx : x∈U) := (van x hx).1
  refine Or.inr ⟨M,model,⟨U,two,van⟩,fun finite ↦ hit (quaternaryNormal_finite_fullHessian (geo.1.map _) M model finite),
    quaternaryBaseLine_essential M U two base marked low,?_⟩
  obtain ⟨d,P,lo,hi,hom,irr,ideal,degree⟩ := quaternaryBaseLine_imageDegree M U two base low
  refine ⟨d,P,?_,hom,irr,ideal,degree⟩
  by_cases three : d=3
  · exact Or.inl three
  have two : d=2 := by omega
  subst d
  refine Or.inr ⟨rfl,M.noConeRelation_quadric_smooth exclude hom irr ?_⟩
  change P∈RingHom.ker (aeval (R:=Alg K) M.outputs).toRingHom
  rw [ideal]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- The original eleven-coordinate count at every coefficient height
outside the smooth-quadric and integral-cubic image alternatives. -/
theorem isotropicPencil_elevenOutsideSmoothOrCubic (K : Type) [Field K] [NumberField K] :
    ∃ A≥(1:ℝ),withEpsilon K 11 (fun F B ↦ pencilCase F 6 Pencil.hasIsotropicFour ∧
      ¬geomNormal F 4 4 NormalForms.baseLineSmoothOrCubic ∧ shortFree F (A*B)) := by
  obtain ⟨A,one,count⟩ := fullHessian_elevenShortFree K
  refine ⟨A,one,count.monoFamily ?_⟩
  rintro F _ geo ⟨pencil,outside,free⟩
  obtain ⟨x,_,rank⟩ := (isotropicPencil_hessian_or_smoothOrCubic geo pencil).resolve_right outside
  exact ⟨pencil.choose_spec.1,⟨x,rank⟩,free⟩

end DimensionGrowth
