/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.QuarticInnerScroll
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.InnerPencilReducedDiscriminant
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.CubicScrollQuarticVertex
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import Mathlib.Algebra.MvPolynomial.Funext

/-! The two actual singular centres put the projected quadric and cubic
into pencils with a common projection coordinate. Their nonzero quartic
resultant is singular along the whole cubic scroll in the equality case. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
namespace SpanningCubicProjection

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n d : ℕ}

omit [IsAlgClosed k] in
/-- The second singular lift removes the quadratic term in the second
projection coordinate of the residual cubic by adding a multiple of Q. -/
theorem twoCentre_discriminant {F : Poly k ((n+1)+1)} {S : Set (Vec k ((n+1)+1))}
    {p q : Vec k ((n+1)+1)} (P : SpanningCubicProjection F S p)
    (E : Vec k (n+1) ≃ₗ[k] Vec k (n+1)) (hq : q∈S) (axis : P.directionMap q=E (Pi.single 0 1))
    {L A : Poly k n} (lin : L.IsHomogeneous 1) (nz : L≠0) (aq : A.IsHomogeneous 2)
    (qsplit : linearPullback E.toLinearMap P.quadric=innerProjectionForm L A) :
    ∃ (t : k) (B C₀ : Poly k n), B.IsHomogeneous 2 ∧ C₀.IsHomogeneous 3 ∧
      linearPullback E.toLinearMap P.residual+(C t*X 0)*linearPullback E.toLinearMap P.quadric=innerProjectionForm B C₀ ∧
      (L*C₀-B*A).IsHomogeneous 4 ∧ L*C₀-B*A≠0 ∧
      zeroLocus k (vanishingIdeal k (Fin.tail '' (E ⁻¹' P.imageClosure)))⊆singularCone (L*C₀-B*A) ∧
      (Ideal.span {innerProjectionForm L A,innerProjectionForm B C₀}).IsRadical := by
  let x := P.frame.symm q
  let t := x 0
  let e : Vec k (n+1) := Pi.single 0 1
  let φ := linearPullback E.toLinearMap
  let ψ := linearPullback E.symm.toLinearMap
  let Q := φ P.quadric
  let G := φ P.residual
  let M : Poly k (n+1) := C t*X 0
  let H := G+M*Q
  have tail : Fin.tail x=E e := axis
  have atX : x∈P.frame ⁻¹' S := by change P.frame (P.frame.symm q)∈S; simpa using hq
  obtain ⟨q0,g0,grad⟩ := (innerProjectionForm_singular P.quadric P.residual (x 0) (Fin.tail x)).mp
    (by simpa only [Fin.cons_self_tail] using P.component.2.2.1 atX)
  rw [tail] at q0 g0 grad
  have qE : eval e Q=0 := (eval_linearPullback ..).trans q0
  have gE : eval e G=0 := (eval_linearPullback ..).trans g0
  have row (i : Fin (n+1)) : t*gradientAt Q e i+gradientAt G e i=0 := by
    change t*gradientAt (linearPullback E.toLinearMap P.quadric) e i+
      gradientAt (linearPullback E.toLinearMap P.residual) e i=0
    rw [gradientAt_linearPullback,gradientAt_linearPullback,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    change x 0*(gradientAt P.quadric (E e) j*E.toLinearMap.toMatrix' j i)+
      gradientAt P.residual (E e) j*E.toLinearMap.toMatrix' j i=0
    linear_combination E.toLinearMap.toMatrix' j i*grad j
  have singular : e∈singularCone H := by
    refine ⟨by change eval e (G+M*Q)=0; rw [map_add,map_mul,qE,gE,mul_zero,add_zero],fun i ↦ ?_⟩
    change gradientAt (G+M*Q) e i=0
    rw [gradientAt_addMultiple qE,show eval e M=t by simp [M,e]]
    exact (add_comm ..).trans (row i)
  have qhom : Q.IsHomogeneous 2 := homogeneous_linearPullback _ P.quadric_hom
  have gh : H.IsHomogeneous 3 := (homogeneous_linearPullback _ P.residual_hom).add
    (((isHomogeneous_X k (0 : Fin (n+1))).C_mul t).mul qhom)
  obtain ⟨B,C₀,bh,ch,hsplit⟩ := cubic_atSingularCentre gh singular
  have undo (f : Poly k (n+1)) : ψ (φ f)=f := MvPolynomial.funext fun z ↦ by
    simp only [ψ,φ,eval_linearPullback,LinearEquiv.coe_toLinearMap,E.apply_symm_apply]
  let aut : Poly k (n+1) ≃ₐ[k] Poly k (n+1) := AlgEquiv.ofAlgHom φ ψ
    (by ext f : 1; exact MvPolynomial.funext fun z ↦ by simp [φ,ψ,eval_linearPullback])
    (by ext i : 1; exact undo (X i))
  have irr : Irreducible Q := (MulEquiv.irreducible_iff aut.toMulEquiv).mpr P.irreducible
  have notDiv : ¬Q∣G := by
    intro div
    have pulls := map_dvd ψ.toRingHom div
    change ψ (φ P.quadric) ∣ ψ (φ P.residual) at pulls
    exact P.irreducible.isRelPrime_iff_not_dvd.mp P.coprime (by simpa only [undo] using pulls)
  have clean : ¬Q∣H := fun h ↦ notDiv (by simpa only [H,add_sub_cancel_right] using dvd_sub h (dvd_mul_left Q M))
  have qeq : Q=innerProjectionForm L A := qsplit
  have nd := innerPencilDiscriminant_ne_zero lin nz (qeq ▸ qhom) (qeq ▸ irr)
    (show ¬innerProjectionForm L A∣innerProjectionForm B C₀ by rw [←qeq,←hsplit]; exact clean)
  have mark (y : Vec k n) (hy : y∈Fin.tail '' (E ⁻¹' P.imageClosure)) : y∈singularCone (L*C₀-B*A) := by
    obtain ⟨z,hz,rfl⟩ := hy
    have pair := singularPair_pullback_addMultiple P.quadric P.residual E.toLinearMap M z (P.imageClosure_singular hz)
    change z∈singularCI ![Q,H] at pair
    rw [qeq,hsplit] at pair
    apply innerPencilDiscriminant_singular L A B C₀ (z 0) (Fin.tail z)
    simpa only [Fin.cons_self_tail] using pair
  have reduced := P.reducedPair (by omega)
  have moved : ((Ideal.span {P.quadric,P.residual}).map aut.toRingEquiv.toRingHom).IsRadical := by
    apply (congrArg Ideal.IsRadical (Ideal.map_comap_of_equiv (I:=Ideal.span {P.quadric,P.residual}) aut.toRingEquiv)).mpr
    exact reduced.comap _
  have image : (Ideal.span {P.quadric,P.residual}).map aut.toRingEquiv.toRingHom=Ideal.span {Q,G} := by
    rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
    rfl
  have member (I : Ideal (Poly k (n+1))) : Q∈I ∧ H∈I ↔ Q∈I ∧ G∈I := by
    apply and_congr_right
    intro qI
    exact I.add_mem_iff_left (I.mul_mem_left M qI)
  have pairEq : Ideal.span {Q,H}=Ideal.span {Q,G} := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rw [Set.insert_subset_iff,Set.singleton_subset_iff]
      apply (member _).mpr
      exact ⟨Ideal.subset_span (Set.mem_insert ..),Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩
    · apply Ideal.span_le.mpr
      rw [Set.insert_subset_iff,Set.singleton_subset_iff]
      apply (member _).mp
      exact ⟨Ideal.subset_span (Set.mem_insert ..),Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩
  refine ⟨t,B,C₀,bh,ch,hsplit,(lin.mul ch).sub (bh.mul aq),nd,fun y hy ↦ ?_,?_⟩
  · exact ⟨hy _ (fun z hz ↦ (mark z hz).1),fun i ↦ hy _ (fun z hz ↦ (mark z hz).2 i)⟩
  · rwa [←qeq,←hsplit,pairEq,←image]

/-- A quintic singular component would give an actual cubic scroll and
a nonzero quartic L C−B A singular on it, with L nonzero on the scroll,
obtained from the original pair of equations in the same second frame. -/
theorem quinticScroll_discriminantGeometry {F : Poly k ((d+4)+1)} {S : Set (Vec k ((d+4)+1))}
    {p : Vec k ((d+4)+1)} (P : SpanningCubicProjection F S p)
    (wide : 3≤d) (point : p∈S) (smooth : finrank k (curveConeTangent (vanishingIdeal k S) p)=d+1)
    (quintic : coneDegree S d 5) :
    ∃ (E : Vec k (d+4) ≃ₗ[k] Vec k (d+4)) (q : Vec k ((d+4)+1)), q∈S ∧ q∉k ∙ p ∧
      P.directionMap q=E (Pi.single 0 1) ∧
      let W := zeroLocus k (vanishingIdeal k (Fin.tail '' (E ⁻¹' P.imageClosure)))
      coneDegree W d 3 ∧ scroll W ∧ closedCone W ∧ (vanishingIdeal k W).IsPrime ∧ Submodule.span k W=⊤ ∧
      ∃ (t : k) (L A B C₀ : Poly k (d+3)),
        L.IsHomogeneous 1 ∧ A.IsHomogeneous 2 ∧ B.IsHomogeneous 2 ∧ C₀.IsHomogeneous 3 ∧
        L∉vanishingIdeal k W ∧ linearPullback E.toLinearMap P.quadric=innerProjectionForm L A ∧
        linearPullback E.toLinearMap P.residual+(C t*X 0)*linearPullback E.toLinearMap P.quadric=innerProjectionForm B C₀ ∧
        (L*C₀-B*A).IsHomogeneous 4 ∧ L*C₀-B*A≠0 ∧ W⊆singularCone (L*C₀-B*A) ∧
        Squarefree (L*C₀-B*A) ∧ effective (L*C₀-B*A)≤6 := by
  obtain ⟨E,⟨q,hq,indep,axis⟩,deg,ss,closed,prime,spans,L,A,lin,aq,proper,_,qsplit⟩ :=
    P.quinticImage_scrollProjection wide point smooth quintic
  have nz : L≠0 := fun z ↦ proper (z ▸ Ideal.zero_mem _)
  obtain ⟨t,B,C₀,bh,ch,hsplit,dh,nd,cut,rad⟩ := P.twoCentre_discriminant E hq axis lin nz aq.neg qsplit
  have openW : L∉vanishingIdeal k (zeroLocus k (vanishingIdeal k (Fin.tail '' (E ⁻¹' P.imageClosure)))) :=
    fun h ↦ proper (vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le _) h)
  exact ⟨E,q,hq,indep,axis,deg,ss,closed,prime,spans,t,L,-A,B,C₀,lin,aq.neg,bh,ch,openW,qsplit,hsplit,dh,nd,cut,
    innerPencilDiscriminant_squarefree prime spans lin openW dh nd cut rad,
    cubicScroll_singularQuartic_effective closed prime spans deg dh cut⟩

/-- The discriminant and its factors in the two original singular-centre frames. -/
theorem quinticScroll_quarticDiscriminant {F : Poly k ((d+4)+1)} {S : Set (Vec k ((d+4)+1))}
    {p : Vec k ((d+4)+1)} (P : SpanningCubicProjection F S p)
    (wide : 3≤d) (point : p∈S) (smooth : finrank k (curveConeTangent (vanishingIdeal k S) p)=d+1)
    (quintic : coneDegree S d 5) :
    ∃ (E : Vec k (d+4) ≃ₗ[k] Vec k (d+4)) (q : Vec k ((d+4)+1)), q∈S ∧ q∉k ∙ p ∧
      P.directionMap q=E (Pi.single 0 1) ∧
      let W := zeroLocus k (vanishingIdeal k (Fin.tail '' (E ⁻¹' P.imageClosure)))
      coneDegree W d 3 ∧ scroll W ∧ ∃ (t : k) (L A B C₀ : Poly k (d+3)),
        L.IsHomogeneous 1 ∧ A.IsHomogeneous 2 ∧ B.IsHomogeneous 2 ∧ C₀.IsHomogeneous 3 ∧
        L∉vanishingIdeal k W ∧ linearPullback E.toLinearMap P.quadric=innerProjectionForm L A ∧
        linearPullback E.toLinearMap P.residual+(C t*X 0)*linearPullback E.toLinearMap P.quadric=innerProjectionForm B C₀ ∧
        (L*C₀-B*A).IsHomogeneous 4 ∧ L*C₀-B*A≠0 ∧ W⊆singularCone (L*C₀-B*A) ∧
        Squarefree (L*C₀-B*A) ∧ effective (L*C₀-B*A)≤6 := by
  obtain ⟨E,q,hq,ind,axis,degree,model,_,_,_,t,split⟩ := P.quinticScroll_discriminantGeometry wide point smooth quintic
  exact ⟨E,q,hq,ind,axis,degree,model,t,split⟩

end SpanningCubicProjection
end DimensionGrowth
