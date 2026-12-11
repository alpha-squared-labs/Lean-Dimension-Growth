/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeSmoothLocus
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeSmallCodimension
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricsThroughSpanningCone
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TernaryPolarPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars

/-! Quadrics cut out an integral nondegenerate variety of minimal degree
set-theoretically in its original embedding. The inverse to inner projection
on a quadratic chart is polynomial after a common scaling. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {m n d c : ℕ}

omit [IsAlgClosed k] in
/-- On a quadric chart the projective inverse extends to every geometric point of the closed image with nonzero polar denominator. -/
theorem quadricInnerProjection_chartLift {S : Set (Vec k n)} (closed : closedCone S)
    (T : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective T) (p : Vec k n)
    (ker : T.ker=k ∙ p) (on : p∈S) (q : coneQuadrics S) {y : Vec k n}
    (proj : T y∈zeroLocus k (vanishingIdeal k (T '' S))) (van : eval y q.val=0)
    (cross : ((quadricHessian k n q.val)*ᵥ p) ⬝ᵥ y≠0) : y∈S := by
  let M := quadricHessian k n q.val
  let a := M *ᵥ p
  let H (x : Vec k n) := (a ⬝ᵥ x) • x-eval x q.val • p
  obtain ⟨R,right⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have split (z) : T (R z)=z := DFunLike.congr_fun right z
  have root : eval p q.val=0 := q.property.2 _ on
  have hom : q.val.IsHomogeneous 2 := q.property.1
  obtain ⟨_,_,diag⟩ := quadricHessian_spec hom
  have ap : a ⬝ᵥ p=0 := (dotProduct_comm a p).trans ((diag p).trans (by rw [root,mul_zero]))
  have invariant (x : Vec k n) (t : k) : H (x+t • p)=H x := by
    have shift := quadric_normalIncrement hom x (t • p)
    rw [hom.eval_smul,root,mul_zero,add_zero,mulVec_smul,smul_dotProduct] at shift
    change eval (x+t • p) q.val=eval x q.val+t*(a ⬝ᵥ x) at shift
    simp only [H,shift,dotProduct_add,dotProduct_smul,ap,smul_zero,add_zero,smul_add,add_smul,smul_smul]
    rw [mul_comm (a ⬝ᵥ x) t]
    abel
  have recover (x : Vec k n) : H (R (T x))=H x := by
    have diff : R (T x)-x∈T.ker := by rw [LinearMap.mem_ker,map_sub,split,sub_self]
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (ker ▸ diff)
    have eq : R (T x)=x+b • p := by rw [hb];abel
    rw [eq,invariant]
  let A := linearPullback R (linForm a)
  let B := linearPullback R q.val
  let f (i : Fin n) := A*linearPullback R (X i)-B*C (p i)
  have coord (z : Vec k m) (i : Fin n) : eval z (f i)=H (R z) i := by
    simp [f,A,B,eval_linearPullback,H,linForm,dotProduct,Pi.smul_apply,smul_eq_mul]
  have hval (z : Vec k m) (g : Poly k n) :
      eval z (aeval (R:=k) f g)=eval (H (R z)) g := by
    change aeval (R:=k) z (aeval _ g)=aeval (R:=k) (H (R z)) g
    rw [comp_aeval_apply]
    exact congrArg (fun v : Vec k n ↦ aeval v g) (funext (coord z))
  have lift : H y∈S := by
    apply closed.1.le
    intro g hg
    have imageEq : aeval (R:=k) f g∈vanishingIdeal k (T '' S) := by
      rintro _ ⟨x,hx,rfl⟩
      apply (hval (T x) g).trans
      rw [recover]
      apply hg
      simpa [H,show eval x q.val=0 from q.property.2 x hx] using closed.2 (a ⬝ᵥ x) x hx
    exact recover y ▸ (hval (T y) g).symm.trans (proj _ imageEq)
  have sm : (a ⬝ᵥ y) • y∈S := by simpa [H,van] using lift
  simpa [smul_smul,show a ⬝ᵥ y≠0 from cross] using closed.2 (a ⬝ᵥ y)⁻¹ _ sm

/-- The quadratic equations of a minimal-degree variety cut out all its
geometric points, also along the common radical of their polar forms. -/
theorem minimalDegree_quadricLocus {S : Set (Vec k n)} (closed : closedCone S)
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤)
    (degree : coneDegree S d (c+1)) (ambient : d+1+c=n) (y : Vec k n) :
    y∈S ↔ ∀ q : coneQuadrics S,eval y q.val=0 := by
  constructor
  · exact fun hy q ↦ q.property.2 _ hy
  induction c generalizing n with
  | zero =>
    intro _
    rw [minimalDegree_fullCone closed prime span degree (by omega)]
    trivial
  | succ c ih =>
    obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
    let M (q : coneQuadrics S) := quadricHessian k (m+1) q.val
    have offRadical (z : Vec k (m+1)) (van : ∀ q : coneQuadrics S,eval z q.val=0)
        (q : coneQuadrics S) (active : M q *ᵥ z≠0) : z∈S := by
      obtain ⟨p,on,test⟩ : ∃ p∈S,p ⬝ᵥ (M q *ᵥ z)≠0 := by
        by_contra! h
        exact active (spanning_dot_eq_zero span h)
      have sym := (quadricHessian_spec (show q.val.IsHomogeneous 2 from q.property.1)).1
      have cross : (M q *ᵥ p) ⬝ᵥ z≠0 := by
        rw [dotProduct_comm,sym.dotProduct_mulVec_comm]
        exact test
      have nonvertex : ∃ x∈S,∃ t : k,x+t • p∉S := by
        by_contra! stable
        have annih : M q *ᵥ p=0 := by
          apply spanning_dot_eq_zero span
          intro x hx
          have shift := quadric_normalIncrement q.property.1 x p
          rw [show eval (x+p) q.val=0 from q.property.2 _ (by simpa using stable x hx 1),
            show eval x q.val=0 from q.property.2 _ hx,show eval p q.val=0 from q.property.2 _ on,
            zero_add,add_zero] at shift
          exact (dotProduct_comm ..).trans shift.symm
        exact cross (by rw [annih,zero_dotProduct])
      obtain ⟨T,onto,ker,cl,pr,sp,deg⟩ := minimalDegree_projectFrom closed prime span degree (by omega)
        (by omega) p on nonvertex
      let Z := zeroLocus k (vanishingIdeal k (T '' S))
      have projection : T z∈Z := by
        apply ih cl pr sp deg (by omega) (T z)
        intro r
        have equations : linearPullback T r.val∈coneQuadrics S := by
          refine ⟨homogeneous_linearPullback _ r.property.1,?_⟩
          intro x hx
          exact (eval_linearPullback ..).trans (r.property.2 _ ((zeroLocus_vanishingIdeal_le _) ⟨x,hx,rfl⟩))
        exact (eval_linearPullback T z r.val).symm.trans (van ⟨_,equations⟩)
      exact quadricInnerProjection_chartLift closed T onto p ker on q projection (van q) cross
    intro van
    by_cases active : ∃ q : coneQuadrics S,M q *ᵥ y≠0
    · obtain ⟨q,hq⟩ := active
      exact offRadical y van q hq
    push Not at active
    have count := minimalDegree_coneQuadrics_finrank closed prime span degree ambient
    obtain ⟨q,nq⟩ := (finrank_pos_iff_exists_ne_zero (R:=k) (M:=coneQuadrics S)).mp (by nlinarith)
    have hom : q.val.IsHomogeneous 2 := q.property.1
    obtain ⟨w,_,p,on,test⟩ := nonzeroQuadric_spanningPair span hom (fun eq ↦ nq (Subtype.ext eq))
    have nonzero : M q *ᵥ p≠0 := by
      have eq : genericGradient p q.val=M q *ᵥ p := by
        funext i
        change eval p (pderiv i q.val)=M q i ⬝ᵥ p
        rw [(quadricHessian_spec hom).2.1 i]
        simp [linForm,dotProduct,M]
      intro h
      exact test (by rw [eq,h,dotProduct_zero])
    have line (t : k) (nt : t≠0) : y+t • p∈S := by
      refine offRadical (y+t • p) ?_ q ?_
      · intro r
        rw [add_comm y (t • p),quadric_normalIncrement r.property.1,show quadricHessian k (m+1) r.val *ᵥ y=0 from active r,
          zero_dotProduct,van,add_zero,add_zero,(show r.val.IsHomogeneous 2 from r.property.1).eval_smul,
          show eval p r.val=0 from r.property.2 _ on,mul_zero]
      · rw [mulVec_add,active,mulVec_smul,zero_add]
        exact smul_ne_zero nt nonzero
    apply closed.1.le
    intro F hF
    obtain ⟨g,values,_⟩ := affineLine_polar_evaluation F y p
    have product : Polynomial.X*g=0 := Polynomial.funext fun t ↦ by
      simp only [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_zero]
      by_cases nt : t=0
      · simp [nt]
      · rw [values,show eval (y+t • p) F=0 from hF _ (line t nt),mul_zero]
    have zero := (mul_eq_zero.mp product).resolve_left Polynomial.X_ne_zero
    simpa [zero] using (values 0).symm

end DimensionGrowth
