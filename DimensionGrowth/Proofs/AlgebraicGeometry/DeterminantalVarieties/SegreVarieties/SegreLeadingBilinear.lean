/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreBilinearQuotient
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.QuinticSegreProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalCubicMatrixGraph
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldQuadricImageFactors
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! The leading bilinear form of the remaining Segre projection cannot
be irreducible. Its factors come from the two different parameter
spaces and therefore identify an actual rank-one matrix functional. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k]

/-- Vanishing in the original matrix frame is equivalent to vanishing
of the polynomial obtained by the full Segre parametrization. -/
theorem segreThreefold_paramKernel (E : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k) {W : Set (Vec k 6)}
    (model : ∀ x,x∈W ↔ ∃ (s t : k) (v : Vec k 3),E x 0=s • v ∧ E x 1=t • v) (Q : Poly k 6) :
    aeval (segreThreefold_forms E) Q=0 ↔ Q∈vanishingIdeal k W := by
  have point (u : Vec k 2) (v : Vec k 3) : E.symm (vecMulVec u v)∈W := by
    apply (model _).mpr
    exact ⟨u 0,u 1,v,by rw [E.apply_symm_apply]; rfl,by rw [E.apply_symm_apply]; rfl⟩
  constructor
  · intro hz x hx
    obtain ⟨s,t,v,a,b⟩ := (model _).mp hx
    have eq : E x=vecMulVec ![s,t] v := by
      funext i
      fin_cases i
      · exact a
      · exact b
    change eval x Q=0
    rw [←E.symm_apply_apply x,eq,←segreThreefold_eval,hz,map_zero]
  · intro h
    apply MvPolynomial.funext
    intro x
    let u (i : Fin 2) := x (i.castAdd 3)
    let v (j : Fin 3) := x (j.natAdd 2)
    have eq : Fin.append u v=x := by funext i; cases i using Fin.addCases (m:=2) (n:=3) <;> simp [u,v,Fin.append_left,Fin.append_right]
    rw [←eq,segreThreefold_eval,map_zero]
    exact h _ (point u v)

/-- The nonzero residual classes remain nonzero modulo the leading form
in the five-parameter Segre ring, where their product becomes zero. -/
theorem segreThreefold_residualDivisibility (E : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k) {W : Set (Vec k 6)}
    (model : ∀ x,x∈W ↔ ∃ (s t : k) (v : Vec k 3),E x 0=s • v ∧ E x 1=t • v)
    {L A B : Poly k 6} (lin : L.IsHomogeneous 1) (qa : A.IsHomogeneous 2) (qb : B.IsHomogeneous 2)
    (proper : L∉vanishingIdeal k W) (data : let J := vanishingIdeal k W⊔Ideal.span {L}; A∉J ∧ B∉J ∧ B*A∈J) :
    let φ := aeval (R:=k) (segreThreefold_forms E)
    (¬φ L∣φ A) ∧ (¬φ L∣φ B) ∧ φ L∣φ B*φ A := by
  let φ := aeval (R:=k) (segreThreefold_forms E)
  let I := vanishingIdeal k W
  let J := I⊔Ideal.span {L}
  have ker := segreThreefold_paramKernel E model
  have nz : φ L≠0 := fun h ↦ proper ((ker _).mp h)
  obtain ⟨na,nb,product⟩ := data
  obtain ⟨f,hf,g,hg,raw⟩ := Submodule.mem_sup.mp product
  obtain ⟨h,rfl⟩ := Ideal.mem_span_singleton.mp hg
  have div : φ L∣φ B*φ A := by
    refine ⟨φ h,?_⟩
    have eq := congrArg φ raw
    rw [map_add,map_mul,map_mul,show φ f=0 from (ker f).mpr hf,zero_add] at eq
    exact eq.symm
  have lifts {Q : Poly k 6} (hom : Q.IsHomogeneous 2) (den : φ L∣φ Q) : Q∈J := by
    obtain ⟨a,_,eq⟩ := segreThreefold_linearQuotient E lin hom nz den
    have cut : Q-L*a∈I := (ker _).mp (by change φ (Q-L*a)=0; rw [map_sub,eq,sub_self])
    have lead : L∈J := (show Ideal.span {L}≤J from le_sup_right) (Ideal.mem_span_singleton_self _)
    simpa using J.add_mem ((show I≤J from le_sup_left) cut) (J.mul_mem_right a lead)
  exact ⟨fun d ↦ na (lifts qa d),fun d ↦ nb (lifts qb d),div⟩

/-- In the presence of the two nonzero residual zero divisors an
irreducible leading bilinear form would make one original lift linear. -/
theorem segreThreefold_leading_reducible (E : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k) {W : Set (Vec k 6)}
    (model : ∀ x,x∈W ↔ ∃ (s t : k) (v : Vec k 3),E x 0=s • v ∧ E x 1=t • v)
    {L A B : Poly k 6} (lin : L.IsHomogeneous 1) (qa : A.IsHomogeneous 2) (qb : B.IsHomogeneous 2)
    (proper : L∉vanishingIdeal k W) (data : let J := vanishingIdeal k W⊔Ideal.span {L}; A∉J ∧ B∉J ∧ B*A∈J) :
    ¬Irreducible (aeval (segreThreefold_forms E) L) := by
  obtain ⟨na,nb,prod⟩ := segreThreefold_residualDivisibility E model lin qa qb proper data
  intro irr
  exact (irr.prime.dvd_or_dvd prod).elim nb na

omit [CharZero k] in
private theorem linearProductZero {V : Type} [AddCommGroup V] [Module k V] (f g : Dual k V)
    (zero : ∀ x,f x*g x=0) : f=0 ∨ g=0 := by
  by_cases nf : f=0
  · exact Or.inl nf
  right
  obtain ⟨x,nx⟩ : ∃ x,f x≠0 := by by_contra! all; exact nf (LinearMap.ext all)
  have gx := (mul_eq_zero.mp (zero x)).resolve_left nx
  apply LinearMap.ext
  intro y
  change g y=0
  by_contra ng
  have fy := (mul_eq_zero.mp (zero y)).resolve_right ng
  have h := zero (x+y)
  rw [map_add,map_add,gx,fy,zero_add,add_zero] at h
  exact (mul_ne_zero nx ng) h

omit [CharZero k] in
private theorem quadric_factors_linear {P : Poly k 5} (hom : P.IsHomogeneous 2) (nz : P≠0)
    (red : ¬Irreducible P) : ∃ f g : Poly k 5,f.IsHomogeneous 1 ∧ g.IsHomogeneous 1 ∧ P=f*g := by
  have deg := hom.totalDegree nz
  have nu : ¬IsUnit P := fun h ↦ by have := (isUnit_iff_totalDegree_of_isReduced.mp h).2; omega
  obtain ⟨f,g,eq,nf,ng⟩ : ∃ f g,P=f*g ∧ ¬IsUnit f ∧ ¬IsUnit g := by
    by_contra! reg
    exact red ⟨nu,fun f g e ↦ or_iff_not_imp_left.mpr (reg f g e)⟩
  have prod : f*g≠0 := eq ▸ nz
  have pos {q : Poly k 5} (nq : q≠0) (nu : ¬IsUnit q) : q.totalDegree≠0 := by
    intro zero
    obtain ⟨c,e⟩ : ∃ c : k,q=C c := ⟨_,totalDegree_eq_zero_iff_eq_C.mp zero⟩
    have nc : c≠0 := by rintro rfl; exact nq (e.trans C_0)
    exact nu (e ▸ (isUnit_iff_ne_zero.mpr nc).map (C : k →+* Poly k 5))
  have pf := pos (left_ne_zero_of_mul prod) nf
  have pg := pos (right_ne_zero_of_mul prod) ng
  have dg := totalDegree_mul_of_isDomain (left_ne_zero_of_mul prod) (right_ne_zero_of_mul prod)
  rw [←eq,deg] at dg
  obtain ⟨a,b⟩ := quadraticLinearFactors_homogeneous (a:=f) (b:=g) (by omega) (by omega) (eq ▸ hom)
  exact ⟨f,g,a,b,eq⟩

/-- A reducible nonzero bilinear form in two row parameters and three
column parameters has a row linear factor and a column linear factor.
Both are defined over the same characteristic-zero field. -/
theorem segreThreefold_rankOneLeading (E : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k) {L : Poly k 6}
    (lin : L.IsHomogeneous 1) (nz : aeval (segreThreefold_forms E) L≠0)
    (red : ¬Irreducible (aeval (segreThreefold_forms E) L)) :
    ∃ (α : Dual k (Vec k 2)) (β : Dual k (Vec k 3)),α≠0 ∧ β≠0 ∧
      ∀ u v,eval (E.symm (vecMulVec u v)) L=α u*β v := by
  let P := aeval (R:=k) (segreThreefold_forms E) L
  obtain ⟨f,g,hf,hg,prod⟩ := quadric_factors_linear (show P.IsHomogeneous 2 from lin.aeval _ (segreThreefold_forms_quadratic E)) nz red
  let U : Vec k 2 →ₗ[k] Vec k 5 := LinearMap.pi (fun h ↦ Fin.addCases (m:=2) (n:=3) (motive:=fun _ ↦ Vec k 2 →ₗ[k] k) (fun i ↦ LinearMap.proj i) (fun _ ↦ 0) h)
  let V : Vec k 3 →ₗ[k] Vec k 5 := LinearMap.pi (fun h ↦ Fin.addCases (m:=2) (n:=3) (motive:=fun _ ↦ Vec k 3 →ₗ[k] k) (fun _ ↦ 0) (fun j ↦ LinearMap.proj j) h)
  have join (u : Vec k 2) (v : Vec k 3) : U u+V v=Fin.append u v := by
    funext i; cases i using Fin.addCases (m:=2) (n:=3) <;> simp [U,V,Fin.append_left,Fin.append_right]
  let a := linearFormEvaluation hf
  let b := linearFormEvaluation hg
  have paired (u : Vec k 2) (v : Vec k 3) :
      eval (E.symm (vecMulVec u v)) L=(a (U u)+a (V v))*(b (U u)+b (V v)) := by
    rw [←map_add,←map_add,join,←segreThreefold_eval,show aeval (segreThreefold_forms E) L=P from rfl,prod,map_mul]
    rfl
  obtain ⟨u₀,v₀,hit⟩ : ∃ u v,eval (E.symm (vecMulVec u v)) L≠0 := by
    by_contra! none
    apply nz (MvPolynomial.funext fun z ↦ ?_)
    have e : Fin.append (fun i : Fin 2 ↦ z (i.castAdd 3)) (fun j : Fin 3 ↦ z (j.natAdd 2))=z := by
      funext i; cases i using Fin.addCases (m:=2) (n:=3) <;> simp [Fin.append_left,Fin.append_right]
    rw [←e,segreThreefold_eval,map_zero,none]
  have origin : eval (0 : Vec k 6) L=0 := by rw [eval_zero]; exact lin.coeff_eq_zero (by simp)
  have row := linearProductZero (a.comp U) (b.comp U) fun x ↦ by
    change a (U x)*b (U x)=0
    simpa only [vecMulVec_zero,map_zero,add_zero,origin] using (paired x 0).symm
  have col := linearProductZero (a.comp V) (b.comp V) fun y ↦ by
    change a (V y)*b (V y)=0
    simpa only [zero_vecMulVec,map_zero,zero_add,origin] using (paired 0 y).symm
  have one (α : Dual k (Vec k 2)) (β : Dual k (Vec k 3)) (eq : ∀ u v,eval (E.symm (vecMulVec u v)) L=α u*β v) :
      α≠0 ∧ β≠0 := ⟨fun z ↦ hit (by rw [eq,z,LinearMap.zero_apply,zero_mul]),fun z ↦ hit (by rw [eq,z,LinearMap.zero_apply,mul_zero])⟩
  have val {r s : ℕ} {q : Vec k r →ₗ[k] k} {J : Vec k s →ₗ[k] Vec k r} (eq : q.comp J=0) (x : Vec k s) : q (J x)=0 :=
    DFunLike.congr_fun eq x
  rcases row with ar | br <;> rcases col with ac | bc
  · exact (hit (by rw [paired,val ar,val ac,zero_add,zero_mul])).elim
  · have eq (u v) : eval (E.symm (vecMulVec u v)) L=(b.comp U) u*(a.comp V) v := by rw [paired,val ar,val bc,zero_add,add_zero,mul_comm]; rfl
    exact ⟨b.comp U,a.comp V,(one _ _ eq).1,(one _ _ eq).2,eq⟩
  · have eq (u v) : eval (E.symm (vecMulVec u v)) L=(a.comp U) u*(b.comp V) v := by rw [paired,val br,val ac,zero_add,add_zero]; rfl
    exact ⟨a.comp U,b.comp V,(one _ _ eq).1,(one _ _ eq).2,eq⟩
  · exact (hit (by rw [paired,val br,val bc,zero_add,mul_zero])).elim

/-- In the eight-variable quintic branch the two original projections select
a rank-one hyperplane of the Segre threefold. The factorization and the
double-centre equations refer to the same two frames. -/
theorem SpanningCubicProjection.quintic_eight_rankOne [IsAlgClosed k]
    {F : Poly k 8} {S : Set (Vec k 8)} {p : Vec k 8}
    (P : SpanningCubicProjection F S p) (full : effective F=8) (point : p∈S)
    (smooth : finrank k (curveConeTangent (vanishingIdeal k S) p)=4) (quintic : coneDegree S 3 5) :
    ∃ (E : Vec k 7 ≃ₗ[k] Vec k 7) (q : Vec k 8),q∈S ∧ q∉k ∙ p ∧ P.directionMap q=E (Pi.single 0 1) ∧
      let W := zeroLocus k (vanishingIdeal k (Fin.tail '' (E ⁻¹' P.imageClosure)))
      ∃ (M : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k),
        (∀ x,x∈W ↔ ∃ (s t : k) (z : Vec k 3),M x 0=s • z ∧ M x 1=t • z) ∧
        ∃ (t : k) (L A B C₀ : Poly k 6),L.IsHomogeneous 1 ∧ A.IsHomogeneous 2 ∧ B.IsHomogeneous 2 ∧ C₀.IsHomogeneous 3 ∧
          L∉vanishingIdeal k W ∧ linearPullback E.toLinearMap P.quadric=innerProjectionForm L A ∧
          linearPullback E.toLinearMap P.residual+(C t*X 0)*linearPullback E.toLinearMap P.quadric=innerProjectionForm B C₀ ∧
          W⊆singularCone (L*C₀-B*A) ∧ Squarefree (L*C₀-B*A) ∧ effective (L*C₀-B*A)=6 ∧
          (let J := vanishingIdeal k W⊔Ideal.span {L}; A∉J ∧ B∉J ∧ B*A∈J) ∧
          ∃ (α : Dual k (Vec k 2)) (β : Dual k (Vec k 3)),α≠0 ∧ β≠0 ∧
            ∀ u v,eval (M.symm (vecMulVec u v)) L=α u*β v := by
  obtain ⟨E,q,hq,ind,axis,M,model,t,L,A,B,C₀,lin,qa,qb,hc,proper,qs,gs,_,cut,sq,rank,na,nb,prod,_⟩ :=
    P.quintic_eight_segre full point smooth quintic
  have nz := fun h ↦ proper ((segreThreefold_paramKernel M model L).mp h)
  have red := segreThreefold_leading_reducible M model lin qa qb proper ⟨na,nb,prod⟩
  exact ⟨E,q,hq,ind,axis,M,model,t,L,A,B,C₀,lin,qa,qb,hc,proper,qs,gs,cut,sq,rank,⟨na,nb,prod⟩,
    segreThreefold_rankOneLeading M lin nz red⟩

end DimensionGrowth
