/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTenGeometricPolarCover
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTenRankFiveCount
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySectionHessian
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import Mathlib.Algebra.MvPolynomial.Funext

/-! In a normal presentation a net of free polars uses only the normal
outputs. A rank-four member detects any marked point, and a rank-three
member detects one of two linearly independent marked points. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

@[expose] def rankOneNormalBaseSpan {k : Type} [Field k] {t f : ℕ} (M : NormalForms k t f) : Submodule k (Vec k t) :=
  Submodule.span k {x | M.mapValue x=0 ∧ (jacobian M.outputs x).rank=1}

@[expose] def quadricHessianEvalLinear {k : Type} [Field k] {n : ℕ} (x : Vec k n) : Poly k n →ₗ[k] Vec k n where
  toFun q := (quadricHessian k n q) *ᵥ x
  map_add' a b := by rw [map_add,Matrix.add_mulVec]
  map_smul' t a := by rw [map_smul,Matrix.smul_mulVec];rfl

theorem quadricHessianEval_gradient {k : Type} [Field k] {n : ℕ} {q : Poly k n}
    (hom : q.IsHomogeneous 2) (x : Vec k n) : quadricHessianEvalLinear x q=gradientAt q x := by
  funext i
  change _=eval x (pderiv i q)
  rw [(quadricHessian_spec hom).2.1]
  simp [quadricHessianEvalLinear,linForm,Matrix.mulVec,dotProduct]

/-- If the marked base vectors span more than the nullity of one regular
member, the restricted output system has a nontrivial rank-one base jet. -/
theorem normalOutputNet_markedLowPencils {k : Type} [Field k] [Infinite k] {t f : ℕ}
    (M : NormalForms k t f) (W : Submodule k (Poly k t)) (dim : finrank k W=3)
    (inc : W≤Submodule.span k (Set.range M.outputs)) (P : W) (regular : 3≤effective P.val)
    (marked : t<effective P.val+finrank k (rankOneNormalBaseSpan M)) : lowPolarPencilCover W := by
  classical
  let R := Submodule.span k (Set.range M.outputs)
  have hom : R≤homogeneousSubmodule (Fin t) k 2 := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact M.quadratic i)
  let A := quadricHessian k t P.val
  have nul := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,quadricHessian_rank_effective (hom (inc P.property)),finrank_fin_fun] at nul
  have visible : ∃ x : Vec k t,M.mapValue x=0 ∧ (jacobian M.outputs x).rank=1 ∧ A *ᵥ x≠0 := by
    by_contra! none
    have sub : rankOneNormalBaseSpan M≤A.mulVecLin.ker := Submodule.span_le.mpr (by rintro x ⟨base,rk⟩;exact none x base rk)
    have le := Submodule.finrank_mono sub
    exact (show ∀ {r d n b : ℕ},r+d=n → n<r+b → b≤d → False by intros;omega) nul marked le
  obtain ⟨x,base,rank,nz⟩ := visible
  let l := A *ᵥ x
  let J := Submodule.span k (Set.range (jacobian M.outputs x).row)
  have dj : finrank k J=1 := (Matrix.finrank_span_range_row _).trans rank
  have into : R≤J.comap (quadricHessianEvalLinear x) := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    change quadricHessianEvalLinear x (M.outputs i)∈J
    rw [quadricHessianEval_gradient (M.quadratic i)]
    exact Submodule.subset_span ⟨i,rfl⟩)
  have incl : k ∙ l≤J := (Submodule.span_singleton_le_iff_mem ..).mpr (into (inc P.property))
  have line : k ∙ l=J := Submodule.eq_of_le_of_finrank_eq incl ((finrank_span_singleton nz).trans dj.symm)
  have zeros : R≤(aeval (R:=k) x).toLinearMap.ker := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩;exact congrFun base i)
  have value : eval x P.val=0 := zeros (inc P.property)
  have iso := (quadricHessian_spec (hom (inc P.property))).2.2 x
  change x ⬝ᵥ l=2*eval x P.val at iso
  apply rankOneBasePoint_lowPolarPencils W dim (fun _ h ↦ hom (inc h)) ⟨P,regular⟩ x l nz
    (by rwa [dotProduct_comm,value,mul_zero] at iso)
  · exact fun q ↦ line ▸ into (inc q.property)
  · exact ⟨P,nz⟩

private theorem cover_of_equiv {k : Type} [Field k] {m n : ℕ}
    (V : Submodule k (Poly k m)) (W : Submodule k (Poly k n)) (e : V ≃ₗ[k] W)
    (rk : ∀ v : V,effective v.val=effective (e v).val) (small : lowPolarPencilCover V) : lowPolarPencilCover W := by
  classical
  obtain ⟨list,nlist,ranks,low⟩ := small
  let image (T : Submodule k V) := T.map e.toLinearMap
  refine ⟨list.image image,Finset.card_image_le.trans nlist,?_,?_⟩
  · rintro T ht;obtain ⟨U,hu,rfl⟩ := Finset.mem_image.mp ht
    exact (e.finrank_map_eq U).le.trans (ranks U hu)
  intro q hq
  have lo : effective (e.symm q).val≤2 := by rwa [rk,e.apply_symm_apply]
  obtain ⟨U,hu,hit⟩ := low (e.symm q) lo
  exact ⟨image U,Finset.mem_image_of_mem _ hu,e.symm q,hit,e.apply_symm_apply q⟩

/-- A surjective normal projection transfers the marked base test without
requiring coordinates for the original singular subspace. -/
theorem pullbackNormalOutputNet_markedLowPencils {k : Type} [Field k] [Infinite k] {t f n : ℕ}
    (M : NormalForms k t f) (N : Vec k n →ₗ[k] Vec k t) (onto : Function.Surjective N)
    (W : Submodule k (Poly k n)) (dim : finrank k W=3)
    (inc : W≤(Submodule.span k (Set.range M.outputs)).map (linearPullback N).toLinearMap)
    (P : W) (regular : 3≤effective P.val) (marked : t<effective P.val+finrank k (rankOneNormalBaseSpan M)) :
    lowPolarPencilCover W := by
  let L := (linearPullback N).toLinearMap
  let V := W.comap L
  let f := LinearMap.codRestrict W (L.comp V.subtype) fun q ↦ q.property
  have inj : Function.Injective L := by
    intro G H eq
    apply MvPolynomial.funext
    intro y
    obtain ⟨x,rfl⟩ := onto y
    exact (eval_linearPullback N x G).symm.trans ((congrArg (eval x) eq).trans (eval_linearPullback N x H))
  let e := LinearEquiv.ofBijective f ⟨fun _ _ h ↦ Subtype.ext (inj (congrArg Subtype.val h)),by
    intro q;obtain ⟨p,_,eq⟩ := inc q.property
    exact ⟨⟨p,by change L p∈W;rw [show L p=q.val from eq];exact q.property⟩,Subtype.ext eq⟩⟩
  have rk (q : V) : effective q.val=effective (e q).val :=
    (surjectiveQuotient_effective N onto (fun x ↦ eval_linearPullback N x q.val)).symm
  apply cover_of_equiv V W e rk
  have sub : V≤Submodule.span k (Set.range M.outputs) := by
    intro q hq;obtain ⟨p,hp,eq⟩ := inc hq
    exact (inj eq) ▸ hp
  let p := e.symm P
  have same : effective p.val=effective P.val := (rk p).trans (congrArg (fun q : W ↦ effective q.val) (e.apply_symm_apply P))
  exact normalOutputNet_markedLowPencils M V (e.finrank_eq.trans dim) sub p (same ▸ regular) (same ▸ marked)

/-- The free-space containment is imposed explicitly on the original
singular directions after extension. Marked points and the normal
presentation may both live over the larger field. -/
theorem geometricFreeDirectionNet_markedLowPencils {k E : Type} [Field k] [Field E] [Infinite E] [Algebra k E]
    {t f n : ℕ} (F : Poly k n) (S : Submodule k (Vec k n)) (dim : directionalRank F S=3)
    (M : NormalForms E t f) (L : Vec E n →ₗ[E] Vec E f × Vec E t) (onto : Function.Surjective L)
    (values : ∀ x,eval x (MvPolynomial.map (algebraMap k E) F)=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    (free : ∀ v∈S,(L (extendVec (algebraMap k E) v)).2=0) (h : Vec k n) (hh : h∈S)
    (reg : 3≤effective (polar F h)) (visible : t<effective (polar F h)+finrank E (rankOneNormalBaseSpan M)) :
    lowPolarPencilCover (directionPolarNet F S) := by
  let W := directionPolarNet F S
  let V := extendedPolarNet E W
  let B := Fintype.linearCombination k fun i ↦ pderiv i F
  have dimW : finrank k W=3 := by
    change finrank k (B.comp S.subtype).range=3
    rw [LinearMap.range_comp,S.range_subtype,←Submodule.span_eq S,Submodule.map_span]
    exact dim
  let N := (LinearMap.snd E (Vec E f) (Vec E t)).comp L
  have surN : Function.Surjective N := fun x ↦ by obtain ⟨z,hz⟩ := onto (0,x);exact ⟨z,congrArg Prod.snd hz⟩
  let R := Submodule.span E (Set.range M.outputs)
  have inc : V≤R.map (linearPullback N).toLinearMap := Submodule.span_le.mpr (by
    rintro _ ⟨q,⟨v,rfl⟩,rfl⟩
    let u := extendVec (algebraMap k E) v.val
    let Q := ∑ i,(L u).1 i • M.outputs i
    have mem : Q∈R := R.sum_mem fun i _ ↦ R.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
    refine ⟨Q,mem,?_⟩
    change linearPullback N Q=MvPolynomial.map (algebraMap k E) (polar F v.val)
    rw [show MvPolynomial.map (algebraMap k E) (polar F v.val)=polar (MvPolynomial.map (algebraMap k E) F) u by
      simp only [polar,smul_eq_C_mul,map_sum,map_mul,MvPolynomial.map_C,pderiv_map,extendVec,u]]
    exact (normalModel_freePolar M L values u (free _ v.property)).symm)
  let q := MvPolynomial.map (algebraMap k E) (polar F h)
  have mem : q∈V := Submodule.subset_span ⟨polar F h,⟨⟨h,hh⟩,rfl⟩,rfl⟩
  have eq : effective q=effective (polar F h) := effective_baseChange _
  exact lowPolarPencilCover_of_extension W dimW (pullbackNormalOutputNet_markedLowPencils M N surN V
    ((extendedPolarNet_finrank (E:=E) W).trans dimW) inc ⟨q,mem⟩ (eq ▸ reg) (eq ▸ visible))

/-- One nonzero marked point suffices for rank four. -/
theorem rankOneNormalBaseSpan_one {k : Type} [Field k] {t f : ℕ} {M : NormalForms k t f} {p : Vec k t}
    (np : p≠0) (base : M.mapValue p=0) (jac : (jacobian M.outputs p).rank=1) : 1≤finrank k (rankOneNormalBaseSpan M) :=
  (finrank_span_singleton np).symm.le.trans (Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem ..).mpr
    (Submodule.subset_span (show M.mapValue p=0 ∧ (jacobian M.outputs p).rank=1 from ⟨base,jac⟩))))

/-- Two independent marked points suffice for rank three. -/
theorem rankOneNormalBaseSpan_two {k : Type} [Field k] {t f : ℕ} {M : NormalForms k t f} {p q : Vec k t}
    (np : p≠0) (off : q∉k ∙ p) (hp : M.mapValue p=0 ∧ (jacobian M.outputs p).rank=1)
    (hq : M.mapValue q=0 ∧ (jacobian M.outputs q).rank=1) : 2≤finrank k (rankOneNormalBaseSpan M) := by
  have dim : finrank k ↥((k ∙ p) ⊔ (k ∙ q))=2 := (Submodule.finrank_sup_span_singleton off).trans (by rw [finrank_span_singleton np])
  exact dim.symm.le.trans (Submodule.finrank_mono (sup_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr (Submodule.subset_span hp))
    ((Submodule.span_singleton_le_iff_mem ..).mpr (Submodule.subset_span hq))))

end DimensionGrowth
