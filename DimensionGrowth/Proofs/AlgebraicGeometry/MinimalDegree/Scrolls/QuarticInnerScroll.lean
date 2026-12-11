/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearInverseProjection
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalQuinticInnerProjection
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeCubics
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.Algebra.MvPolynomial.Funext

/-! A spanning integral quartic in codimension three contained in a quadric admits a birational
inner projection to a cubic scroll. The quadric in the classification for a spanning singular
component gives such a projection of every putative quintic's first image. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n d : ℕ}

omit [IsAlgClosed k] in
/-- Choose a point outside the radical of the quadric on the given
spanning set. The quadric recovers the coordinate along that point. -/
theorem quadricInnerProjection_chart {S T : Set (Vec k (n+1))} (subset : T⊆S) (spans : Submodule.span k T=⊤)
    {Q : Poly k (n+1)} (hom : Q.IsHomogeneous 2) (nz : Q≠0) (van : Q∈vanishingIdeal k S) :
    ∃ E : Vec k (n+1) ≃ₗ[k] Vec k (n+1), E (Pi.single 0 1)∈T ∧
      ∃ A B : Poly k n,A.IsHomogeneous 1 ∧ B.IsHomogeneous 2 ∧
        A∉vanishingIdeal k (Fin.tail '' (E ⁻¹' S)) ∧
        (∀ x∈E ⁻¹' S,x 0*eval (Fin.tail x) A=eval (Fin.tail x) B) ∧
        linearPullback E.toLinearMap Q=innerProjectionForm A (-B) := by
  obtain ⟨H⟩ := quadraticPolar_exists hom
  have test (l : Module.Dual k (Vec k (n+1))) (on : ∀ x∈T,l x=0) (z : Vec k (n+1)) : l z=0 :=
    (show Submodule.span k T ≤ l.ker from Submodule.span_le.mpr on) (spans ▸ Submodule.mem_top)
  obtain ⟨p,hp,w,hw,pair⟩ : ∃ p∈T,∃ w∈T,H.form p w≠0 := by
    by_contra! all
    have every (p : Vec k (n+1)) (hp : p∈T) (z : Vec k (n+1)) : H.form p z=0 := test _ (all p hp) z
    apply nz
    apply MvPolynomial.funext
    intro z
    have diag := test (H.form z) (fun p hp ↦ (H.symm.eq z p).trans (every p hp z)) z
    rw [H.diagonal] at diag
    exact ((mul_eq_zero.mp diag).resolve_left (by norm_num)).trans (map_zero _).symm
  have np : p≠0 := by rintro rfl; exact pair (by simp)
  let e : Vec k (n+1) := Pi.single 0 1
  have ne : e≠0 := fun h ↦ (one_ne_zero : (1:k)≠0) (by simpa [e] using congrFun h 0)
  let f := (LinearEquiv.toSpanNonzeroSingleton k _ e ne).symm.trans (LinearEquiv.toSpanNonzeroSingleton k _ p np)
  obtain ⟨E,restrict⟩ := Submodule.exists_linearEquiv_restrict_eq f
  have centre : E e=p := by
    have h := restrict (LinearEquiv.toSpanNonzeroSingleton k _ e ne 1)
    simp only [f,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at h
    simpa only [LinearEquiv.toSpanNonzeroSingleton_one] using h.symm
  let V : Vec k n →ₗ[k] Vec k (n+1) := LinearMap.pi (Fin.cons 0 (fun i ↦ LinearMap.proj i))
  let D := E.toLinearMap.comp V
  have split (x : Vec k (n+1)) : E x=x 0 • p+D (Fin.tail x) := by
    have eq : x=x 0 • e+V (Fin.tail x) := by
      funext i
      cases i using Fin.cases <;> simp [e,V,Fin.succ_ne_zero,Fin.tail]
    exact (congrArg E eq).trans (by simp [centre,D])
  have zeroQ (x) (hx : x∈S) : eval x Q=0 := van x hx
  have diag : H.form p p=0 := (H.diagonal p).trans (by rw [zeroQ p (subset hp),mul_zero])
  let A := functionalPolynomial ((H.form p).comp D)
  let B := -linearPullback D Q
  have den (x : Vec k (n+1)) : eval (Fin.tail x) A=H.form p (E x) := by
    rw [eval_functionalPolynomial,split]
    simp [diag]
  have value (x : Vec k (n+1)) : eval (E x) Q=x 0*eval (Fin.tail x) A-eval (Fin.tail x) B := by
    let y := D (Fin.tail x)
    have on : H.form (x 0 • p+y) (x 0 • p+y)=2*eval (E x) Q := by
      rw [show x 0 • p+y=E x from (split x).symm]
      exact H.diagonal _
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      diag,mul_zero,zero_add,H.symm.eq y p,H.diagonal y] at on
    rw [eval_functionalPolynomial,map_neg,eval_linearPullback]
    change eval (E x) Q=x 0*H.form p y- -eval y Q
    linear_combination -on/2
  refine ⟨E,centre.symm ▸ hp,A,B,functionalPolynomial_hom _,(homogeneous_linearPullback D hom).neg,?_,?_,?_⟩
  · intro zero
    let x := E.symm w
    have inside : E x∈S := by simpa [x] using subset hw
    have h := (den x).symm.trans (zero _ ⟨x,inside,rfl⟩)
    exact pair (by simpa [x] using h)
  · intro x hx
    exact sub_eq_zero.mp ((value x).symm.trans (zeroQ _ hx))
  · apply MvPolynomial.funext
    intro x
    apply (eval_linearPullback E.toLinearMap x Q).trans ((value x).trans ?_)
    have h := innerProjectionForm_eval A (-B) (x 0) (Fin.tail x)
    rw [Fin.cons_self_tail,map_neg,←sub_eq_add_neg] at h
    exact h.symm

/-- The centre, its frame, and the cubic scroll are in the same coordinates.
The open inverse is the one furnished by the original quadric. -/
theorem quarticOnQuadric_cubicInnerScroll {S T : Set (Vec k ((d+3)+1))} (closed : closedCone S)
    (prime : (vanishingIdeal k S).IsPrime) (spans : Submodule.span k S=⊤) (degree : coneDegree S d 4)
    (subset : T⊆S) (centres : Submodule.span k T=⊤)
    {Q : Poly k ((d+3)+1)} (hom : Q.IsHomogeneous 2) (nz : Q≠0) (van : Q∈vanishingIdeal k S) :
    ∃ E : Vec k ((d+3)+1) ≃ₗ[k] Vec k ((d+3)+1), E (Pi.single 0 1)∈T ∧
      let U := E ⁻¹' S
      let C := zeroLocus k (vanishingIdeal k (Fin.tail '' U))
      coneDegree C d 3 ∧ scroll C ∧ closedCone C ∧ (vanishingIdeal k C).IsPrime ∧ Submodule.span k C=⊤ ∧
      ∃ A B : Poly k (d+3), A.IsHomogeneous 1 ∧ B.IsHomogeneous 2 ∧
        A∉vanishingIdeal k (Fin.tail '' U) ∧ (∀ x∈U,x 0*eval (Fin.tail x) A=eval (Fin.tail x) B) ∧
        linearPullback E.toLinearMap Q=innerProjectionForm A (-B) := by
  obtain ⟨E,p,A,B,lin,quad,proper,rel,eq⟩ := quadricInnerProjection_chart subset centres hom nz van
  let U := E ⁻¹' S
  have changeI : vanishingIdeal k U=linearChangeIdeal E (vanishingIdeal k S) := vanishingIdeal_preimage_linearFrame S E
  have closedU : closedCone U := by
    refine ⟨?_,fun t x hx ↦ show E (t • x)∈S from (map_smul E t x).symm ▸ closed.2 t (E x) hx⟩
    change zeroLocus k (vanishingIdeal k U)=U
    rw [changeI]
    ext x
    exact (linearChangeIdeal_points E _ x).trans (Set.ext_iff.mp closed.1 (E x))
  have primU := prime_surjection_preimage E.toLinearMap E.surjective prime
  have images : E.symm '' S=U := Set.ext fun x ↦
    ⟨fun ⟨y,hy,eq⟩ ↦ eq ▸ (show E (E.symm y)∈S by simpa),fun h ↦ ⟨E x,h,E.symm_apply_apply x⟩⟩
  have spanU : Submodule.span k U=⊤ := by
    rw [←images,←show Submodule.map E.symm.toLinearMap (Submodule.span k S)=Submodule.span k (E.symm '' S)
      from Submodule.map_span ..,spans,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr E.symm.surjective
  have degU : coneDegree U d 4 := by
    change DimDegree (vanishingIdeal k U) d 4
    rw [changeI]
    exact linearChangeIdeal_dimDegree E degree
  obtain ⟨cl,pr,sp,b,deg,lb,ub⟩ := linearInverse_innerProjection closedU primU spanU degU
    (c:=2) (by omega) (subset p) proper rel
  have three : b=3 := by omega
  subst b
  exact ⟨E,p,deg,minimalDegree_cubic_scroll cl pr sp deg,cl,pr,sp,A,B,lin,quad,proper,rel,eq⟩

/-- In the putative quintic equality case of `Claim.ambientSpanRecognition` the actual quartic
inner image admits a second inner projection to a cubic scroll. -/
theorem SpanningCubicProjection.quinticImage_scrollProjection {F : Poly k ((d+4)+1)}
    {S : Set (Vec k ((d+4)+1))} {p : Vec k ((d+4)+1)} (P : SpanningCubicProjection F S p)
    (wide : 3≤d) (point : p∈S)
    (smooth : finrank k (curveConeTangent (vanishingIdeal k S) p)=d+1) (quintic : coneDegree S d 5) :
    ∃ E : Vec k (d+4) ≃ₗ[k] Vec k (d+4),
      (∃ q∈S,q∉k ∙ p ∧ P.directionMap q=E (Pi.single 0 1)) ∧
      let U := E ⁻¹' P.imageClosure
      let C := zeroLocus k (vanishingIdeal k (Fin.tail '' U))
      coneDegree C d 3 ∧ scroll C ∧ closedCone C ∧ (vanishingIdeal k C).IsPrime ∧ Submodule.span k C=⊤ ∧
      ∃ A B : Poly k (d+3), A.IsHomogeneous 1 ∧ B.IsHomogeneous 2 ∧
        A∉vanishingIdeal k (Fin.tail '' U) ∧ (∀ x∈U,x 0*eval (Fin.tail x) A=eval (Fin.tail x) B) ∧
        linearPullback E.toLinearMap P.quadric=innerProjectionForm A (-B) := by
  have quartic : coneDegree P.imageClosure d 4 := by
    simpa using P.quinticImage_quartic (by omega) point (by simpa using smooth) (by simpa using quintic)
  obtain ⟨prime,spans⟩ := innerProjection_imageGeometry P.component.2.1 P.spans
  let J := vanishingIdeal k (Fin.tail '' (P.frame ⁻¹' S))
  let _ : J.IsPrime := prime
  have same : vanishingIdeal k P.imageClosure=J := IsPrime.vanishingIdeal_zeroLocus J
  have cl : closedCone P.imageClosure := ⟨by change zeroLocus k _=zeroLocus k J; rw [same],fun t _ ↦ P.imageClosure_scale t⟩
  have sp : Submodule.span k P.imageClosure=⊤ := top_unique (spans ▸ Submodule.span_mono (zeroLocus_vanishingIdeal_le _))
  obtain ⟨E,⟨x,hx,axis⟩,data⟩ := quarticOnQuadric_cubicInnerScroll cl (same.symm ▸ prime) sp quartic
    (zeroLocus_vanishingIdeal_le _) spans P.quadric_hom P.irreducible.ne_zero
    (fun y hy ↦ ((innerProjection_pairCriterion P.quadric P.residual y).mp (P.imageClosure_singular hy)).1)
  have dir : P.directionMap (P.frame x)=E (Pi.single 0 1) := by
    funext i
    change P.frame.symm (P.frame x) i.succ=_
    rw [P.frame.symm_apply_apply]
    exact congrFun axis i
  refine ⟨E,⟨P.frame x,hx,?_,dir⟩,data⟩
  intro dependent
  have zero : P.directionMap (P.frame x)=0 := (show P.frame x∈P.directionMap.ker by rwa [P.directionMap_ker])
  have ne : (Pi.single 0 1 : Vec k (d+4))≠0 := fun h ↦ (one_ne_zero : (1:k)≠0) (by simpa using congrFun h 0)
  exact ne (E.injective ((dir.symm.trans zero).trans E.map_zero.symm))

end DimensionGrowth
