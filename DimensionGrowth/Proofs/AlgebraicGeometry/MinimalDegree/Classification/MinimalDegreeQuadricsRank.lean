/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricsThroughSpanningCone
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.AmbientSmoothCentre
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A maximal polar rank is attained on the original cone. The quadrics
in its kernel are exactly the equations of the projection from the marked
point. This gives an induction for the number of quadrics at minimal degree. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] {m n : ℕ}

/-- On a spanning integral cone one of its own points realizes a polar
rank large enough to bound the total space of quadratic equations. -/
theorem coneQuadrics_exists_polarRank [CharZero k] {S : Set (Vec k n)}
    (prime : (vanishingIdeal k S).IsPrime) (spans : Submodule.span k S=⊤) :
    ∃ p∈S,let r := finrank k ((polarEvaluation p).domRestrict (coneQuadrics S)).range
      2*finrank k (coneQuadrics S)≤r*(r+1) := by
  classical
  let I := vanishingIdeal k S
  let A := Poly k n ⧸ I
  let : I.IsPrime := prime
  let : IsDomain A := inferInstanceAs (IsDomain (Poly k n ⧸ I))
  let L := FractionRing A
  let φ := (IsScalarTower.toAlgHom k A L).comp (Ideal.Quotient.mkₐ k I)
  let x (i : Fin n) := φ (X i)
  have evaluation : aeval x=φ := by ext i; simp [x]
  have generic (f : Poly k n) : aeval x f=0 ↔ ∀ p∈S,eval p f=0 := by
    rw [evaluation]
    change algebraMap A L (Ideal.Quotient.mk I f)=0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective A L),Ideal.Quotient.eq_zero_iff_mem]
    rfl
  let W := coneQuadrics S
  let b := finBasis k W
  let M : Matrix (Fin n) (Fin (finrank k W)) (Poly k n) := fun i j ↦ pderiv i (b j).val
  have gr : (M.map (aeval x)).rank=finrank L (conormalSpan x W) := by
    rw [←conormalSpan_basis x W,←finrank_span_range_col]; rfl
  let s := (M.map (aeval x)).rank
  obtain ⟨a,c,unit⟩ := (flagFrame_rank_iff_minor (M.map (aeval x)) s).mp le_rfl
  let η := (aeval (R:=k) x).toRingHom
  change ((M.map η).submatrix a c).det≠0 at unit
  rw [←η.map_det_submatrix] at unit
  obtain ⟨p,on,active⟩ : ∃ p∈S,eval p ((M.submatrix a c).det)≠0 := by
    by_contra! h
    exact unit ((generic _).mpr h)
  have bound : s≤(M.map (eval p)).rank := (flagFrame_rank_iff_minor _ s).mpr
    ⟨a,c,by rwa [←(eval p).map_det_submatrix]⟩
  let e := (polarEvaluation p).domRestrict W
  have ground : e.range=conormalSpan (L:=k) p W := by
    change (polarEvaluation p ∘ₗ W.subtype).range=_
    rw [LinearMap.range_comp,Submodule.range_subtype]
    change W.map (polarEvaluation p)=Submodule.span k ((polarEvaluation (k:=k) p) '' (W : Set (Poly k n)))
    rw [←Submodule.map_span,Submodule.span_eq]
  have point : (M.map (eval p)).rank=finrank k e.range := by
    rw [ground,←conormalSpan_basis p W,←finrank_span_range_col];rfl
  have ge : finrank L (conormalSpan x W)≤finrank k e.range := gr ▸ (point ▸ bound)
  exact ⟨p,on,(spanningQuadrics_polarRank spans x generic W (fun _ h ↦ h.1)).trans
    (Nat.mul_le_mul ge (Nat.add_le_add_right ge _))⟩

/-- Once every point with a nonzero polar sees the lower-dimensional
quadratic ideal in its kernel, the full codimension gain is forced. -/
theorem coneQuadrics_lower_of_projectedKernels [CharZero k] {S : Set (Vec k n)} {c : ℕ}
    (prime : (vanishingIdeal k S).IsPrime) (spans : Submodule.span k S=⊤)
    (nonzero : 0<finrank k (coneQuadrics S))
    (kernels : ∀ p∈S,let e := (polarEvaluation p).domRestrict (coneQuadrics S)
      0<finrank k e.range → c*(c+1)≤2*finrank k e.ker) :
    (c+1)*(c+2)≤2*finrank k (coneQuadrics S) := by
  obtain ⟨p,on,bound⟩ := coneQuadrics_exists_polarRank prime spans
  let e := (polarEvaluation p).domRestrict (coneQuadrics S)
  let r := finrank k e.range
  change 2*finrank k (coneQuadrics S)≤r*(r+1) at bound
  have pos : 0<r := by by_contra! h;rw [show r=0 by omega] at bound; omega
  have ker := kernels p on pos
  have rank : r+finrank k e.ker=finrank k (coneQuadrics S) := e.finrank_range_add_finrank_ker
  have high : c<r := by
    by_contra! low
    have upper := Nat.mul_le_mul low (Nat.add_le_add_right low 1)
    change c*(c+1)≤2*finrank k e.ker at ker
    omega
  change c*(c+1)≤2*finrank k e.ker at ker
  nlinarith

theorem quadric_vertex_of_gradient_zero [CharZero k] (q : Poly k n) (hom : q.IsHomogeneous 2)
    (p : Vec k n) (zero : genericGradient p q=0) : p∈vertex q := by
  change polar q p=0
  apply MvPolynomial.funext
  intro z
  rw [map_zero,eval_polar_eq_dot_gradient]
  change p ⬝ᵥ genericGradient z q=0
  rw [quadraticGradient_swap p z hom,zero,dotProduct_zero]

/-- A translation vertex has zero gradient for every quadratic equation
of the spanning cone. Thus a point of positive polar rank is a valid
centre for dimension-preserving inner projection. -/
theorem coneQuadrics_positiveRank_nonvertex [CharZero k] {S : Set (Vec k n)}
    (span : Submodule.span k S=⊤) (p : Vec k n)
    (pos : 0<finrank k ((polarEvaluation p).domRestrict (coneQuadrics S)).range) :
    ∃ x∈S, ∃ a : k,x+a • p∉S := by
  by_contra! stable
  let e := (polarEvaluation p).domRestrict (coneQuadrics S)
  have zero (q : coneQuadrics S) : e q=0 := by
    change genericGradient p q.val=0
    apply spanning_dot_eq_zero span
    intro x on
    rw [quadraticGradient_swap x p q.property.1]
    obtain ⟨f,val,der⟩ := affineLine_polar_evaluation q.val x p
    have empty : f=0 := Polynomial.funext fun a ↦ by
      rw [val,Polynomial.eval_zero]
      exact q.property.2 _ (stable x on a)
    have cross := der 0
    rw [empty,Polynomial.derivative_zero,Polynomial.eval_zero,zero_smul,add_zero,eval_polar_eq_dot_gradient] at cross
    exact cross.symm
  have eq : e=0 := LinearMap.ext zero
  change 0<finrank k e.range at pos
  rw [eq,LinearMap.range_zero,finrank_bot] at pos
  exact (Nat.lt_irrefl _) pos

/-- Pullback along a projection with one-dimensional kernel identifies
the polar kernel with all the quadrics on the closed projected image. -/
theorem coneQuadrics_projectionKernel_finrank [CharZero k] (S : Set (Vec k n))
    (T : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective T) (p : Vec k n) (tp : T p=0)
    (ker : T.ker≤k ∙ p) :
    let Z := zeroLocus k (vanishingIdeal k (T '' S))
    finrank k ((polarEvaluation p).domRestrict (coneQuadrics S)).ker=finrank k (coneQuadrics Z) := by
  classical
  intro Z
  obtain ⟨R,right⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have split (y) : T (R y)=y := DFunLike.congr_fun right y
  let e := (polarEvaluation p).domRestrict (coneQuadrics S)
  have mem (q : coneQuadrics Z) : linearPullback T q.val∈coneQuadrics S := by
    refine ⟨homogeneous_linearPullback _ q.property.1,?_⟩
    intro x hx
    exact (eval_linearPullback T x q.val).trans (q.property.2 _ ((zeroLocus_vanishingIdeal_le _) ⟨x,hx,rfl⟩))
  let lift := (((linearPullback T).toLinearMap.comp (coneQuadrics Z).subtype).codRestrict (coneQuadrics S) mem)
  have kills (q : coneQuadrics Z) : lift q∈e.ker := by
    ext i
    change gradientAt (linearPullback T q.val) p i=0
    rw [gradientAt_linearPullback,tp]
    apply Finset.sum_eq_zero
    intro j _
    have h : (pderiv j q.val).IsHomogeneous 1 := (show q.val.IsHomogeneous 2 from q.property.1).pderiv
    have zero : gradientAt q.val 0 j=0 := by
      change eval 0 (pderiv j q.val)=0
      rw [eval_zero]
      exact h.coeff_eq_zero (d:=0) (by simp)
    rw [zero,zero_mul]
  let toKer := lift.codRestrict e.ker kills
  have recover (f : e.ker) (x : Vec k n) : eval (R (T x)) f.val.val=eval x f.val.val := by
    have rad := quadric_vertex_of_gradient_zero f.val.val f.val.property.1 p f.property
    have inside : x-R (T x)∈T.ker := by rw [LinearMap.mem_ker,map_sub,split,sub_self]
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (ker inside)
    have eq : x=R (T x)+a • p := by rw [ha]; abel
    conv_rhs => rw [eq]
    exact (eval_add_vertex _ rad _ _).symm
  have ontoKer : Function.Surjective toKer := by
    intro f
    let q := linearPullback R f.val.val
    have van : q∈vanishingIdeal k (T '' S) := by
      rintro _ ⟨x,hx,rfl⟩
      exact (eval_linearPullback ..).trans ((recover f x).trans (f.val.property.2 x hx))
    refine ⟨⟨q,homogeneous_linearPullback R f.val.property.1,fun y hy ↦ hy q van⟩,Subtype.ext (Subtype.ext ?_)⟩
    apply MvPolynomial.funext
    intro x
    change eval x (linearPullback T (linearPullback R f.val.val))=_
    rw [eval_linearPullback,eval_linearPullback,recover]
  have inj : Function.Injective toKer := by
    intro q s eq
    apply Subtype.ext
    apply MvPolynomial.funext
    intro y
    obtain ⟨x,rfl⟩ := onto y
    exact (eval_linearPullback T x q.val).symm.trans
      ((congrArg (fun u : e.ker ↦ eval x u.val.val) eq).trans (eval_linearPullback T x s.val))
  exact (LinearEquiv.ofBijective toKer ⟨inj,ontoKer⟩).finrank_eq.symm

end DimensionGrowth
