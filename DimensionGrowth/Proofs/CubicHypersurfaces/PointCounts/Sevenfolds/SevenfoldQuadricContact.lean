/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFourDimensionalQuadric
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldGeneralContact
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagActivePolars
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputSingularSpan
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ResidualConicLines
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The transverse rank-four branch of a six-dimensional vector span.
The general Gauss contact space projects onto the full normal quotient.
On the flag hyperplane this forces the restricted cubic to vanish. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n R : ℕ}

omit [CharZero k] in
/-- On the flag hyperplane, polars with a direction in the span are
constant under translation along the span. -/
theorem normalFlag_sectionPolar_translation_of_odd [NeZero (2:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    {v s p : Vec k n} (hv : v∈S) (hs : s∈S) (hp : p∈H) :
    eval (p+s) (polar F v)=eval p (polar F v) := by
  obtain ⟨y,Q,_,sym,hyper,grad,_,_⟩ := flag.2.2.2
  have orth : p ⬝ᵥ y=0 := (dotProduct_comm ..).trans ((Set.ext_iff.mp hyper p).mp hp)
  have cross : v ⬝ᵥ hessian F p *ᵥ s=0 := by
    rw [cubicHessian_triple_swap hom,normalGradient_hessianPair hom sym grad hv hs,
      dotProduct_smul,smul_eq_mul,orth,mul_zero]
  have tang : v ⬝ᵥ gradientAt F s=0 := (eval_polar_eq_dot_gradient ..).symm.trans
    (normalFlag_sectionTangents flag hs (flag.2.1 hv))
  rw [eval_polar_eq_dot_gradient,eval_polar_eq_dot_gradient]
  change v ⬝ᵥ gradientAt F (p+s)=v ⬝ᵥ gradientAt F p
  rw [cubicGradient_add hom,dotProduct_add,dotProduct_add,cross,tang,add_zero,add_zero]

theorem normalFlag_sectionPolar_translation {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    {v s p : Vec k n} (hv : v∈S) (hs : s∈S) (hp : p∈H) :
    eval (p+s) (polar F v)=eval p (polar F v) :=
  normalFlag_sectionPolar_translation_of_odd hom flag hv hs hp

/-- In the transverse rank-four case a large contact space meets the
quadric's span in at most one dimension. Its image in the normal
quotient therefore has full dimension three. -/
theorem sevenfold_activeContact_spans {F : Poly k 9} (hom : F.IsHomogeneous 3)
    {A S H L : Submodule k (Vec k 9)} (flag : normalFlag F A S H 4) (ds : finrank k S=6)
    (da : finrank k A=2) {x a : Vec k 9} (ha : a∈A) (out : x∉H)
    (active : eval x (polar F a)≠0) (dl : 4≤finrank k L) (contact : linearGaussContact F x L) :
    L ⊔ S=⊤ := by
  let g := gradientAt F x
  let M := hessian F x
  have ag : a ⬝ᵥ g ≠ 0 := fun z ↦ active ((eval_polar_eq_dot_gradient ..).trans z)
  have along (s : Vec k 9) (hs : s∈L) : M *ᵥ s∈k ∙ g := by
    have inside := (k ∙ g).sub_mem
      ((k ∙ g).sub_mem (contact.2.2 _ (L.add_mem contact.1 hs)) (contact.2.2 _ hs)) (contact.2.2 _ contact.1)
    rw [cubicGradient_add hom] at inside
    simpa [g,M] using inside
  have killed (s : Vec k 9) (hs : s∈L ⊓ S) : M *ᵥ s=0 := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (along s hs.1)
    have zero : a ⬝ᵥ M *ᵥ s=0 := by
      rw [show M=hessian F x from rfl,cubicHessian_triple_swap hom,
        normalFlag_radicalHessian hom flag ha s hs.2,dotProduct_zero]
    rw [←hc,dotProduct_smul,smul_eq_mul] at zero
    rw [←hc,(mul_eq_zero.mp zero).resolve_right ag,zero_smul]
  obtain ⟨_,_,_,y,Q,_,sym,hyper,grad,rad,_⟩ := flag
  have xy : x ⬝ᵥ y≠0 := fun z ↦ out ((Set.ext_iff.mp hyper x).mpr ((dotProduct_comm ..).trans z))
  have sub : L ⊓ S≤A := by
    intro s hs
    apply (Set.ext_iff.mp rad s).mpr ⟨hs.2,?_⟩
    intro z hz
    have zero : z ⬝ᵥ M *ᵥ s=0 := by rw [killed s hs,dotProduct_zero]
    rw [show M=hessian F x from rfl,cubicHessian_triple_swap hom,
      normalGradient_hessianPair hom sym grad hz hs.2,dotProduct_smul,smul_eq_mul] at zero
    exact (mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right xy)).resolve_left (by norm_num)
  have strict : L ⊓ S<A := lt_of_le_of_ne sub (fun eq ↦ by
    have ka := killed a (eq.symm ▸ ha)
    have zero : x ⬝ᵥ M *ᵥ a=0 := by rw [ka,dotProduct_zero]
    rw [show M=hessian F x from rfl,(hessian_isSymm F x).dotProduct_mulVec_comm,
      cubicHessian_mul_self hom,dotProduct_smul,smul_eq_mul] at zero
    exact ag ((mul_eq_zero.mp zero).resolve_left (by norm_num)))
  have bound := Submodule.finrank_lt_finrank_of_lt strict
  have size := Submodule.finrank_sup_add_finrank_inf_eq L S
  apply Submodule.eq_top_of_finrank_eq
  have cap := Submodule.finrank_le (L ⊔ S)
  rw [finrank_fin_fun] at cap ⊢
  omega

/-- A six-dimensional vector span with transverse rank four and an
active radical is incompatible with a Gauss cone of dimension five.
The proof uses the linear contact spaces of the original cubic. -/
theorem sevenfold_quadricRankFour_largeGauss [IsAlgClosed k] {F : Poly k 9}
    (hom : F.IsHomogeneous 3) (irr : Irreducible F) (sd : dimAtMost (singularCone F) 7)
    {A S H : Submodule k (Vec k 9)} (flag : normalFlag F A S H 4)
    (ds : finrank k S=6) (da : finrank k A=2) (extra : kernelSpace F<A) :
    6 ≤ affineDim (gaussCone F) := by
  by_contra small
  let I := Ideal.span {F}
  have prime : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  have proper (B : Poly k 9) (degree : B.totalDegree<3) (nz : B≠0) : B∉I := by
    intro h
    have bound := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp h) nz
    rw [hom.totalDegree irr.ne_zero] at bound
    omega
  obtain ⟨a,ha,active⟩ := Set.not_subset.mp (show ¬A≤kernelSpace F from not_le_of_gt extra)
  have ba : polar F a≠0 := fun eq ↦ active (Submodule.subset_span (show a∈vertex F from eq))
  have lowPolar (u : Vec k 9) : (polar F u).totalDegree<3 := (cubicPolar_homogeneous hom u).totalDegree_le.trans_lt (by decide)
  have hr : finrank k H+1=9 := flag.2.2.1
  obtain ⟨D,linear,nd,van⟩ := linearForm_on_proper_subspace H (fun h ↦ by
    rw [h,finrank_top,finrank_fin_fun] at hr; omega)
  obtain ⟨p,hp,pF⟩ := irreducibleCubic_properHyperplane (m:=8) F hom irr H (Nat.succ.inj hr)
  have lift (P : Poly k 9) (openP : P∉I) : ∃ (x : Vec k 9) (c : k), c≠0 ∧
      eval x P≠0 ∧ eval x (polar F a)≠0 ∧
      ∀ v∈S, eval p (polar F v)=c*eval x (polar F v) := by
    have prod : P * (polar F a * D)∉I := fun h ↦ (prime.mem_or_mem h).elim openP
      (fun h' ↦ (prime.mem_or_mem h').elim (proper _ (lowPolar a) ba)
        (proper _ (linear.totalDegree_le.trans_lt (by decide)) nd))
    obtain ⟨x,_,test,_,_,L,dl,contact⟩ := sevenfold_linearContact_onOpen hom irr sd small ∅ (Or.inl rfl) _ prod
    simp only [map_mul] at test
    have xa := left_ne_zero_of_mul (right_ne_zero_of_mul test)
    have off : x∉H := fun hx ↦ right_ne_zero_of_mul (right_ne_zero_of_mul test) (van x hx)
    have total := sevenfold_activeContact_spans hom flag ds da ha off xa dl contact
    obtain ⟨w,hw,s,hs,sum⟩ := Submodule.mem_sup.mp (show p∈L ⊔ S from total.symm ▸ Submodule.mem_top)
    have wh : w∈H := by
      have sub := H.sub_mem hp (flag.2.1 hs)
      rwa [←sum,add_sub_cancel_right] at sub
    obtain ⟨c,grad⟩ := Submodule.mem_span_singleton.mp (contact.2.2 w hw)
    have atW (v : Vec k 9) : eval w (polar F v)=c*eval x (polar F v) := by
      rw [eval_polar_eq_dot_gradient,eval_polar_eq_dot_gradient]
      change v ⬝ᵥ gradientAt F w=c*(v ⬝ᵥ gradientAt F x)
      rw [←grad,dotProduct_smul,smul_eq_mul]
    have rootS : eval s F=0 := (mul_eq_zero.mp ((cubic_selfPolar hom s).symm.trans
      (normalFlag_sectionTangents flag hs (flag.2.1 hs)))).resolve_left (by norm_num)
    have nc : c≠0 := by
      intro zero
      apply pF
      rw [←sum,cubic_add_polars hom,contact.2.1 w hw,rootS,atW,zero,zero_mul,
        normalFlag_sectionTangents flag hs wh,add_zero,add_zero,add_zero]
    refine ⟨x,c,nc,left_ne_zero_of_mul test,xa,fun v hv ↦ ?_⟩
    rw [←sum,normalFlag_sectionPolar_translation hom flag hv hs wh,atW]
  obtain ⟨x,c,nc,_,xa,relation⟩ := lift 1 (fun h ↦ prime.ne_top (I.eq_top_iff_one.mpr h))
  let b := eval p (polar F a)
  have nb : b≠0 := by change eval p (polar F a)≠0; rw [relation a (flag.1 ha)]; exact mul_ne_zero nc xa
  obtain ⟨v,hv,va⟩ := Set.not_subset.mp (show ¬S≤A from fun h ↦ by have := Submodule.finrank_mono h; omega)
  let u := b • v-eval p (polar F v) • a
  have us : u∈S := S.sub_mem (S.smul_mem _ hv) (S.smul_mem _ (flag.1 ha))
  have nonzero : polar F u≠0 := by
    intro zero
    have inside := extra.le (Submodule.subset_span (show u∈vertex F from zero))
    apply va ((A.smul_mem_iff nb).mp ?_)
    simpa only [u,sub_add_cancel] using A.add_mem inside (A.smul_mem (eval p (polar F v)) ha)
  obtain ⟨z,d,nd,nz,_,rel⟩ := lift (polar F u) (proper _ (lowPolar u) nonzero)
  have vanU : eval p (polar F u)=0 := by
    rw [eval_polar_eq_dot_gradient]
    change (b • v-eval p (polar F v) • a) ⬝ᵥ gradientAt F p=0
    rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,
      ←show eval p (polar F v)=v ⬝ᵥ gradientAt F p from eval_polar_eq_dot_gradient ..,
      ←show b=a ⬝ᵥ gradientAt F p from eval_polar_eq_dot_gradient ..,mul_comm,sub_self]
  exact mul_ne_zero nd nz ((rel u us).symm.trans vanU)

end DimensionGrowth
