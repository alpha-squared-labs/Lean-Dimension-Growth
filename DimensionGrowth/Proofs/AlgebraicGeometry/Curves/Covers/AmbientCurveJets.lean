/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.CurveLinearSections
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! Counting simple and double intersections on an integral projective
curve. A value and one derivative in a nonradial tangent direction
give independent conditions in the homogeneous coordinate ring. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

private def jetDerivation (v : Vec k n) : Derivation k (Poly k n) (Poly k n) := ∑ i, v i • pderiv i

private def jetAt (x v : Vec k n) : Poly k n →ₗ[k] k :=
  (aeval x).toLinearMap.comp (jetDerivation v).toLinearMap

private theorem jetAt_eq (x v : Vec k n) (P : Poly k n) : jetAt x v P=eval x (polar P v) := by
  change eval x ((∑ i, v i • pderiv i : Derivation k (Poly k n) (Poly k n)) P)=_
  simp [polar]

private theorem jetAt_mul (x v : Vec k n) (P Q : Poly k n) :
    jetAt x v (P*Q)=eval x P*jetAt x v Q+eval x Q*jetAt x v P := by
  change eval x (jetDerivation v (P*Q))=_
  rw [(jetDerivation v).leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]
  rfl

private theorem tangentJet_separator (S : Finset (Point k n)) (q : S) (v : Vec k n)
    (nonradial : v∉k ∙ q.val.rep) (u : ℕ) (large : S.card≤u) :
    ∃ P : Poly k n, P.IsHomogeneous (2*u+1) ∧ (∀ x : S,eval x.val.rep P=0) ∧
      jetAt q.val.rep v P≠0 ∧ ∀ x : S,x≠q → ∀ w,jetAt x.val.rep w P=0 := by
  obtain ⟨A,hom,nz,other⟩ := homogeneous_projective_separator S u large q
  obtain ⟨f,test,ker⟩ := Submodule.exists_le_ker_of_notMem nonradial
  let L := functionalPolynomial f
  have zero : eval q.val.rep L=0 := (eval_functionalPolynomial ..).trans
    (ker (Submodule.mem_span_singleton_self _))
  have deriv : jetAt q.val.rep v L=f v := by
    rw [jetAt_eq,polar_homogeneous_one (functionalPolynomial_hom f),eval_C,eval_functionalPolynomial]
  refine ⟨(A*A)*L,?_,?_,?_,?_⟩
  · simpa only [two_mul] using (hom.mul hom).mul (functionalPolynomial_hom f)
  · intro x
    by_cases eq : x=q
    · simp [eq,zero]
    · simp [other x eq]
  · simp only [jetAt_mul,map_mul,zero,zero_mul,add_zero,deriv]
    exact mul_ne_zero (mul_ne_zero nz nz) test
  · intro x different w
    simp only [jetAt_mul,map_mul,other x different,zero_mul,mul_zero,add_zero]

/-- Counting a specified set of marked projective points twice uses
only one nonradial tangent vector at each mark. Ideals may be
nonreduced. The comparison takes place in one common homogeneous piece. -/
theorem projectiveJet_hilbertLower (I : Ideal (Poly k n)) (S : Finset (Point k n)) (marks : Finset S)
    (v : marks → Vec k n) (nonradial : ∀ j, v j∉k ∙ j.val.val.rep)
    (inside : ∀ x : S,x.val∈idealPoints I)
    (tangent : ∀ j : marks,∀ F∈I,eval j.val.val.rep (polar F (v j))=0)
    (u : ℕ) (large : S.card≤u) : S.card+marks.card≤hilbertFunction I (2*u+1) := by
  classical
  let degree := 2*u+1
  let H := homogeneousSubmodule (Fin n) k degree
  let π := Ideal.Quotient.mkₐ k I
  let V := H.map π.toLinearMap
  let _ : Module.Finite k V := Module.Finite.map _ _
  choose A homA nzA otherA using homogeneous_projective_separator S degree (by dsimp only [degree];omega)
  choose B homB valB nzB otherB using fun j : marks ↦ tangentJet_separator S j.val (v j) (nonradial j) u large
  let P : S ⊕ marks → Poly k n := Sum.elim A B
  have hom : ∀ i,P i∈H := by
    rintro (x | j)
    · exact homA x
    · exact homB j
  let z (i : S ⊕ marks) : V := ⟨π (P i),P i,hom i,rfl⟩
  have ind : LinearIndependent k z := by
    apply Fintype.linearIndependent_iff.mpr
    intro c relation
    let F := ∑ i, c i • P i
    have van : F∈I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have eq := congrArg Subtype.val relation
      change (π F)=0
      simpa only [F,π,map_sum,map_smul,Submodule.coe_sum,SetLike.val_smul,z,Submodule.coe_zero] using eq
    have left (x : S) : c (.inl x)=0 := by
      have eq := inside x F van
      change (aeval (R:=k) x.val.rep).toLinearMap F=0 at eq
      simp only [F,map_sum,map_smul] at eq
      simp only [P,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,AlgHom.toLinearMap_apply,
        aeval_eq_eval,valB,smul_eq_mul,mul_zero,Finset.sum_const_zero,add_zero] at eq
      rw [Finset.sum_eq_single x (fun j _ neq ↦ by rw [otherA j x neq.symm,mul_zero]) (by simp)] at eq
      exact (mul_eq_zero.mp eq).resolve_right (nzA x)
    rintro (x | j)
    · exact left x
    · have eq := tangent j F van
      rw [←jetAt_eq] at eq
      simp only [F,P,map_sum,map_smul,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,left,zero_smul,
        Finset.sum_const_zero,zero_add,smul_eq_mul] at eq
      rw [Finset.sum_eq_single j (fun l _ neq ↦ by rw [otherB l j.val (fun eq ↦ neq (Subtype.ext eq.symm)) (v j),mul_zero])
        (by simp)] at eq
      exact (mul_eq_zero.mp eq).resolve_right (nzB j)
  have bound := ind.fintype_card_le_finrank
  change _ ≤ finrank k V
  simpa only [Fintype.card_sum,Fintype.card_coe] using bound

/-- The vector tangent space of the affine cone, cut out by the
differentials of every polynomial of its homogeneous ideal. -/
def curveConeTangent (I : Ideal (Poly k n)) (x : Vec k n) : Submodule k (Vec k n) :=
  ⨅ P : I, (Fintype.linearCombination k fun i ↦ eval x (pderiv i P.val)).ker

private def curveDifferential (F : Poly k n) (x : Vec k n) : Module.Dual k (Vec k n) :=
  Fintype.linearCombination k fun i ↦ eval x (pderiv i F)

private theorem curveDifferential_apply (F : Poly k n) (x v : Vec k n) :
    curveDifferential F x v=eval x (polar F v) := by
  simp [curveDifferential,Fintype.linearCombination_apply,polar,smul_eq_C_mul]

theorem mem_curveConeTangent (I : Ideal (Poly k n)) (x v : Vec k n) :
    v∈curveConeTangent I x ↔ ∀ F∈I,eval x (polar F v)=0 := by
  change v∈⨅ P : I,(curveDifferential P.val x).ker ↔ _
  simp only [Submodule.mem_iInf,LinearMap.mem_ker,curveDifferential_apply,Subtype.forall]

/-- Away from the residual scheme, the tangent space of a component
agrees with that of the scheme-theoretic union. -/
theorem curveConeTangent_inter_of_avoids (I J : Ideal (Poly k n)) (x : Vec k n)
    (on : x∈zeroLocus k I) (away : x∉zeroLocus k J) :
    curveConeTangent (I ⊓ J) x=curveConeTangent I x := by
  obtain ⟨B,hB,unit⟩ : ∃ B∈J,eval x B≠0 := by
    by_contra! h
    exact away (fun B hB ↦ h B hB)
  ext v
  rw [mem_curveConeTangent,mem_curveConeTangent]
  refine ⟨fun t F hF ↦ ?_,fun t F hF ↦ t F hF.1⟩
  have eq := t (B*F) ⟨I.mul_mem_left _ hF,J.mul_mem_right _ hB⟩
  rw [←jetAt_eq,jetAt_mul,show eval x F=0 from on F hF,zero_mul,add_zero] at eq
  exact (jetAt_eq x v F).symm.trans ((mul_eq_zero.mp eq).resolve_left unit)

private theorem mem_curveConeTangent_pair (Q G : Poly k n) (x v : Vec k n)
    (qzero : eval x Q=0) (gzero : eval x G=0) :
    v∈curveConeTangent (Ideal.span {Q,G}) x ↔ eval x (polar Q v)=0 ∧ eval x (polar G v)=0 := by
  rw [mem_curveConeTangent]
  constructor
  · exact fun t ↦ ⟨t Q (Ideal.subset_span (Set.mem_insert _ _)),
      t G (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩
  · rintro ⟨dq,dg⟩ F hF
    obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp hF
    rw [←jetAt_eq,map_add,jetAt_mul,jetAt_mul,jetAt_eq x v Q,jetAt_eq x v G]
    simp only [dq,dg,qzero,gzero,mul_zero,zero_mul,add_zero]

/-- Dependent differentials of the two defining equations force cone
tangent dimension at least three at a point of a space complete
intersection. The assertion holds for any two equations. -/
theorem spaceSection_tangentRank_of_dependentPolars (Q G : Poly k 4) (x : Vec k 4)
    (qzero : eval x Q=0) (gzero : eval x G=0) (a b : k) (nonzero : a≠0 ∨ b≠0)
    (dependent : ∀ v,a*eval x (polar Q v)+b*eval x (polar G v)=0) :
    3≤finrank k (curveConeTangent (Ideal.span {Q,G}) x) := by
  have rank (f : Module.Dual k (Vec k 4)) : 3≤finrank k f.ker := by
    have cap := f.range.finrank_le
    have eq := f.finrank_range_add_finrank_ker
    rw [finrank_fin_fun] at eq
    rw [finrank_self] at cap
    omega
  rcases nonzero with na | nb
  · apply (rank (curveDifferential G x)).trans (Submodule.finrank_mono ?_)
    intro v h
    have dg : eval x (polar G v)=0 := (curveDifferential_apply G x v).symm.trans h
    have e := dependent v
    rw [dg,mul_zero,add_zero] at e
    exact (mem_curveConeTangent_pair Q G x v qzero gzero).mpr ⟨(mul_eq_zero.mp e).resolve_left na,dg⟩
  · apply (rank (curveDifferential Q x)).trans (Submodule.finrank_mono ?_)
    intro v h
    have dq : eval x (polar Q v)=0 := (curveDifferential_apply Q x v).symm.trans h
    have e := dependent v
    rw [dq,mul_zero,zero_add] at e
    exact (mem_curveConeTangent_pair Q G x v qzero gzero).mpr ⟨dq,(mul_eq_zero.mp e).resolve_left nb⟩

/-- Intersecting a cone tangent space of dimension at least three
with the differential of an arbitrary additional equation leaves a
direction independent of the chosen projective representative. -/
private theorem curveSection_direction (I : Ideal (Poly k n)) (F : Poly k n) (x : Vec k n)
    (singular : 3≤finrank k (curveConeTangent I x)) :
    ∃ v : Vec k n,v∉k ∙ x ∧ v∈curveConeTangent I x ∧ eval x (polar F v)=0 := by
  let U := curveConeTangent I x
  let f := (curveDifferential F x).comp U.subtype
  have rangeBound : finrank k f.range≤1 := f.range.finrank_le.trans_eq (by simp)
  have nullity := f.finrank_range_add_finrank_ker
  have size : 2≤finrank k f.ker := by change 3≤finrank k U at singular; omega
  let W := f.ker.map U.subtype
  have sizeW : 2≤finrank k W := size.trans_eq (Submodule.equivMapOfInjective _ U.subtype_injective f.ker).finrank_eq
  have out : ¬W≤k ∙ x := by
    intro sub
    have rank := Submodule.finrank_mono sub
    have one : finrank k (k ∙ x)≤1 := finrank_span_le_card ({x} : Set (Vec k n))
    omega
  obtain ⟨v,⟨w,hw,rfl⟩,ind⟩ := Set.not_subset.mp out
  exact ⟨w.val,ind,w.property,(curveDifferential_apply F x w.val).symm.trans (LinearMap.mem_ker.mp hw)⟩

/-- If the homogeneous coordinate ring has more degree-`r` sections
than prescribed rational points, some form through them cuts the
scheme properly when its ideal is prime. -/
theorem exists_form_through_of_card_lt_hilbert (I : Ideal (Poly k n)) (S : Finset (Point k n))
    (inside : ∀ x : S,x.val∈idealPoints I) {r : ℕ} (room : S.card<hilbertFunction I r) :
    ∃ F : Poly k n,F.IsHomogeneous r ∧ F∉I ∧ ∀ x : S,eval x.val.rep F=0 := by
  let π := Ideal.Quotient.mkₐ k I
  let V := (homogeneousSubmodule (Fin n) k r).map π.toLinearMap
  let _ : Module.Finite k V := Module.Finite.map _ _
  let ev (x : S) := Ideal.Quotient.liftₐ I (aeval x.val.rep : Poly k n →ₐ[k] k)
    (fun F hF ↦ inside x F hF)
  let e := LinearMap.pi (fun x : S ↦ (ev x).toLinearMap.comp V.subtype)
  have dim : finrank k (S → k)<finrank k V := by
    rw [finrank_fintype_fun_eq_card,Fintype.card_coe]
    exact room
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f:=e) dim)
  obtain ⟨F,hom,rep⟩ := z.property
  refine ⟨F,hom,fun h ↦ nz (Subtype.ext (rep.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h))),?_⟩
  intro x
  have eq := congrFun (LinearMap.mem_ker.mp hz) x
  change ev x z.val=0 at eq
  rwa [←rep] at eq

/-- At each marked point the differential of the auxiliary hypersurface
costs at most one tangent dimension. The degree of its actual
zero-dimensional intersection therefore counts every marked point twice. -/
theorem curve_markedPoint_bezout (I : Ideal (Poly k n)) {δ r : ℕ}
    (prime : IsProjectiveIdeal I) (degree : DimDegree I 1 δ) (hr : 0<r)
    (S : Finset (Point k n)) (marks : Finset S) (inside : ∀ x : S,x.val∈idealPoints I)
    (singular : ∀ j : marks,3≤finrank k (curveConeTangent I j.val.val.rep))
    (room : S.card<hilbertFunction I r) : S.card+marks.card≤r*δ := by
  obtain ⟨F,hom,proper,van⟩ := exists_form_through_of_card_lt_hilbert I S inside room
  let J := I ⊔ Ideal.span {F}
  have onJ (x : S) : x.val∈idealPoints J :=
    (mem_zeroLocus_principalSection I F x.val.rep).mpr ⟨inside x,van x⟩
  choose v nonradial tang dF using fun j : marks ↦ curveSection_direction I F j.val.val.rep (singular j)
  have onJets (j : marks) (P : Poly k n) (hP : P∈J) : eval j.val.val.rep (polar P (v j))=0 := by
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hP
    obtain ⟨t,rfl⟩ := Ideal.mem_span_singleton.mp hb
    rw [←jetAt_eq,map_add,jetAt_mul,jetAt_eq,jetAt_eq,jetAt_eq,
      (mem_curveConeTangent I _ _).mp (tang j) a ha,van j.val,dF j]
    simp
  obtain ⟨T,stable⟩ := eventually_constant_hilbert (section_dimDegree (d:=0) I prime degree hom proper hr)
  let u := max T S.card
  have lower := projectiveJet_hilbertLower J S marks v nonradial onJ onJets u (le_max_right ..)
  exact lower.trans_eq (stable _ (by dsimp only [u];omega))

end DimensionGrowth
