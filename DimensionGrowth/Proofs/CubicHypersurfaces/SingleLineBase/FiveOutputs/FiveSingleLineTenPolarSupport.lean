/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTenPolarNet
import Mathlib.LinearAlgebra.Projection
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-! Projecting a net of quadrics along a low-rank member, after restriction
of its matrices to the kernel of that member. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

@[expose] def lowPolarPencilCover {k : Type} [Field k] {n : ℕ} (W : Submodule k (Poly k n)) : Prop :=
  ∃ E : Finset (Submodule k W), E.card≤7 ∧ (∀ U∈E,finrank k U≤2) ∧
    ∀ Z : W,effective Z.val≤2 → ∃ U∈E,Z∈U

private theorem matrixMinorSlopes {k : Type} [Field k] [Infinite k] {n m : ℕ}
    (P Q : Mat k n) (high : m≤P.rank) :
    ∃ T : Finset k,T.card≤m ∧ ∀ t∉T,m≤(P+t • Q).rank := by
  classical
  obtain ⟨r,c,nz⟩ := (flagFrame_rank_iff_minor P m).mp high
  let A := P.submatrix r c
  let B := Q.submatrix r c
  let M := (Polynomial.X : Polynomial k) • B.map Polynomial.C+A.map Polynomial.C
  let D := M.det
  have val (t : k) : D.eval t=((P+t • Q).submatrix r c).det := by
    change Polynomial.evalRingHom t M.det = _
    rw [(Polynomial.evalRingHom t).map_det]
    apply congrArg Matrix.det
    ext i j
    simp [M,A,B,smul_eq_mul,add_comm,Matrix.map_apply]
    exact mul_comm ..
  have nonzero : D≠0 := fun zero ↦ nz (by simpa [zero] using (val 0).symm)
  have degree : D.natDegree≤m := (Polynomial.natDegree_det_X_add_C_le B A).trans_eq (Fintype.card_fin m)
  refine ⟨D.roots.toFinset,(Multiset.toFinset_card_le _).trans (D.card_roots'.trans degree),?_⟩
  intro t outside
  have regular : D.eval t≠0 := fun eq ↦ outside (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nonzero).mpr eq))
  exact (flagFrame_rank_iff_minor _ _).mpr ⟨r,c,(val t) ▸ regular⟩

private theorem projectedNet_lowPencils {k : Type} [Field k] [Infinite k] {n m : ℕ}
    (W : Submodule k (Poly k n)) (dim : finrank k W=3) (A p : W) (na : A≠0)
    (f : W →ₗ[k] Mat k n) (van : f A=0) (high : m≤(f p).rank) (pos : 0<m) (small : m≤6)
    (low : ∀ z : W,effective z.val≤2 → (f z).rank<m) : lowPolarPencilCover W := by
  classical
  let : Module.Finite k W := Module.finite_of_finrank_pos (by omega)
  have outside : p∉ k ∙ A := by
    rintro h
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp h
    simp [van] at high
    omega
  let V := (k ∙ A) ⊔ (k ∙ p)
  have vd : finrank k V=2 := (Submodule.finrank_sup_span_singleton outside).trans (by rw [finrank_span_singleton na])
  have proper : V≠⊤ := fun e ↦ by rw [e,finrank_top,dim] at vd;omega
  obtain ⟨q,hq⟩ := SetLike.exists_notMem_of_ne_top V proper
  have full : V ⊔ (k ∙ q)=⊤ := Submodule.eq_top_of_finrank_eq
    ((Submodule.finrank_sup_span_singleton hq).trans (by rw [vd,dim]))
  obtain ⟨T,size,regular⟩ := matrixMinorSlopes (f p) (f q) high
  let pencil (x : W) := (k ∙ A) ⊔ (k ∙ x)
  let sl (t : k) := pencil (p+t • q)
  let E := insert (pencil q) (T.image sl)
  have price (x : W) : finrank k (pencil x)≤2 :=
    (Submodule.finrank_add_le_finrank_add_finrank ..).trans (by
      rw [finrank_span_singleton na];by_cases z : x=0
      · rw [z,Submodule.span_zero_singleton,finrank_bot];decide
      · rw [finrank_span_singleton z])
  refine ⟨E,(Finset.card_insert_le ..).trans (by have := Finset.card_image_le (s:=T) (f:=sl);omega),?_,?_⟩
  · intro U hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact price _
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hu
    exact price _
  intro Z hz
  obtain ⟨v,hv,z,hz',eq⟩ := Submodule.mem_sup.mp (show Z∈V ⊔ k ∙ q from full ▸ Submodule.mem_top)
  obtain ⟨a,ha,b,hb,eqv⟩ := Submodule.mem_sup.mp hv
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hb
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hz'
  have val : Z=r • A+(s • p+t • q) := by rw [←eq,←eqv,add_assoc]
  by_cases hs : s=0
  · refine ⟨pencil q,Finset.mem_insert_self ..,?_⟩
    rw [val,hs,zero_smul,zero_add]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have norm : Z=r • A+s • (p+(t/s) • q) := by
    rw [val,smul_add,smul_smul,show s*(t/s)=t by field_simp]
  have measured : f Z=s • (f p+(t/s) • f q) := by rw [norm,map_add,map_smul,map_smul,van,smul_zero,zero_add,map_add,map_smul]
  have slope : t/s∈T := by
    by_contra out
    have bound := low Z hz
    rw [measured,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hs)] at bound
    exact (Nat.not_le_of_gt bound) (regular _ out)
  refine ⟨sl (t/s),Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ slope),?_⟩
  rw [norm]
  exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

private def tensorRestriction {k : Type} [Field k] {n : ℕ} (W : Submodule k (Poly k n))
    (J : Mat k n) : W →ₗ[k] Mat k n where
  toFun z := quadricHessian k n z.val * J
  map_add' x y := by change quadricHessian k n (x.val+y.val)*J=_;rw [map_add,add_mul]
  map_smul' c x := by change quadricHessian k n (c • x.val)*J=_;rw [map_smul,smul_mul_assoc];rfl

private theorem restrictionRank {k : Type} [Field k] {n : ℕ} (P J : Mat k n) :
    (P*J).rank+finrank k ↥(J.mulVecLin.range ⊓ P.mulVecLin.ker)=finrank k J.mulVecLin.range := by
  let R := J.mulVecLin.range
  have h := (P.mulVecLin.domRestrict R).finrank_range_add_finrank_ker
  rw [LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype,
    LinearMap.range_domRestrict] at h
  rw [←Matrix.finrank_range_mulVecLin,Matrix.mulVecLin_mul,LinearMap.range_comp]
  exact h

private theorem existsProjector {k : Type} [Field k] {n : ℕ} (A : Mat k n) :
    ∃ J : Mat k n,J.mulVecLin.range=A.mulVecLin.ker ∧ A*J=0 := by
  let R := A.mulVecLin.ker
  obtain ⟨U,compl⟩ := R.exists_isCompl
  let J := (R.projection U compl).toMatrix'
  have range : J.mulVecLin.range=R := by rw [LinearMap.mulVecLin_toMatrix',Submodule.range_projection]
  refine ⟨J,range,?_⟩
  apply Matrix.mulVecLin_injective
  rw [Matrix.mulVecLin_zero,Matrix.mulVecLin_mul,←LinearMap.range_le_ker_iff,range]

private theorem restrictionCoverOrSupport {k : Type} [Field k] [Infinite k] {n : ℕ}
    (W : Submodule k (Poly k n)) (dim : finrank k W=3) (p : W)
    (handle : ∀ a : W,effective a.val≤2 → ¬(quadricHessian k n p.val).mulVecLin.ker≤
      (quadricHessian k n a.val).mulVecLin.ker → lowPolarPencilCover W) :
    lowPolarPencilCover W ∨ ∀ z : W,(quadricHessian k n p.val).mulVecLin.ker≤
      (quadricHessian k n z.val).mulVecLin.ker := by
  classical
  let : Module.Finite k W := Module.finite_of_finrank_pos (by omega)
  let P := quadricHessian k n p.val
  obtain ⟨J,range,_⟩ := existsProjector P
  let f := tensorRestriction W J
  have test (z : W) : f z=0 ↔ P.mulVecLin.ker≤(quadricHessian k n z.val).mulVecLin.ker := by
    rw [←range,LinearMap.range_le_ker_iff,←Matrix.mulVecLin_mul]
    change quadricHessian k n z.val*J=0 ↔ (quadricHessian k n z.val*J).mulVecLin=0
    rw [←Matrix.mulVecLin_zero (R:=k) (m:=Fin n) (n:=Fin n),Matrix.mulVecLin_injective.eq_iff]
  by_cases all : ∀ z : W,P.mulVecLin.ker≤(quadricHessian k n z.val).mulVecLin.ker
  · exact Or.inr all
  left
  by_cases anchor : ∃ a : W,effective a.val≤2 ∧ ¬P.mulVecLin.ker≤(quadricHessian k n a.val).mulVecLin.ker
  · obtain ⟨a,low,off⟩ := anchor;exact handle a low off
  have proper : f.ker≠⊤ := fun top ↦ all (fun z ↦ (test z).mp (show z∈f.ker from top ▸ Submodule.mem_top))
  have dimension := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
  rw [finrank_top,dim] at dimension
  refine ⟨{f.ker},by simp,by simpa using (show finrank k f.ker≤2 by omega),?_⟩
  intro z low
  exact ⟨f.ker,Finset.mem_singleton_self _,(test z).mpr (by_contra (fun no ↦ anchor ⟨z,low,no⟩))⟩

/-- A net with a rank-four member has boundedly many pencils of rank-two
members unless all its matrices have the same four-dimensional support. -/
theorem rankFourNet_lowPencils_or_commonKernel {k : Type} [Field k] [Infinite k] {n : ℕ}
    (W : Submodule k (Poly k n)) (dim : finrank k W=3) (hom : ∀ z∈W,z.IsHomogeneous 2)
    (p : W) (high : effective p.val=4) : lowPolarPencilCover W ∨
    ∀ z : W,(quadricHessian k n p.val).mulVecLin.ker≤(quadricHessian k n z.val).mulVecLin.ker := by
  apply restrictionCoverOrSupport W dim p
  intro a low off
  let P := quadricHessian k n p.val
  let A := quadricHessian k n a.val
  have notzero : a≠0 := by
    rintro rfl
    simp at off
  obtain ⟨J,range,killed⟩ := existsProjector A
  have strict : A.mulVecLin.ker ⊓ P.mulVecLin.ker<P.mulVecLin.ker := lt_of_le_of_ne inf_le_right
    (fun h ↦ off (h ▸ inf_le_left))
  have drop := Submodule.finrank_lt_finrank_of_lt strict
  have kerP := P.mulVecLin.finrank_range_add_finrank_ker
  have kerA := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun,quadricHessian_rank_effective (hom _ p.property),high] at kerP
  rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun,quadricHessian_rank_effective (hom _ a.property)] at kerA
  have dimR := restrictionRank P J
  rw [range] at dimR
  apply projectedNet_lowPencils W dim a p notzero (tensorRestriction W J) killed (m:=3)
    (by change 3≤(P*J).rank;omega) (by decide) (by decide)
  intro z hz
  change (quadricHessian k n z.val*J).rank<3
  have bound := Matrix.rank_mul_le_left (quadricHessian k n z.val) J
  rw [quadricHessian_rank_effective (hom _ z.property)] at bound
  omega

private theorem symmetric_ker_add {k : Type} [Field k] {n : ℕ} {A Z : Mat k n}
    (sa : A.IsSymm) (sz : Z.IsSymm) (full : A.mulVecLin.ker ⊔ Z.mulVecLin.ker=⊤) :
    (A+Z).mulVecLin.ker=A.mulVecLin.ker ⊓ Z.mulVecLin.ker := by
  ext x
  change (A+Z) *ᵥ x=0 ↔ A *ᵥ x=0 ∧ Z *ᵥ x=0
  rw [Matrix.add_mulVec]
  constructor
  · intro eq
    have cancel : A *ᵥ x=-(Z *ᵥ x) := eq_neg_of_add_eq_zero_left eq
    have vanish (u : Vec k n) : u ⬝ᵥ A *ᵥ x=0 := by
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (show u∈A.mulVecLin.ker ⊔ Z.mulVecLin.ker from full ▸ Submodule.mem_top)
      change A *ᵥ a=0 at ha
      change Z *ᵥ b=0 at hb
      rw [add_dotProduct,sa.dotProduct_mulVec_comm (x:=a),ha,dotProduct_zero,zero_add,cancel,
        dotProduct_neg,sz.dotProduct_mulVec_comm,hb,dotProduct_zero,neg_zero]
    have az : A *ᵥ x=0 := funext fun i ↦ by simpa only [single_one_dotProduct,Pi.zero_apply] using vanish (Pi.single i 1)
    exact ⟨az,by simpa [az] using eq⟩
  · rintro ⟨a,z⟩;simp [a,z]

private theorem restrictedLowRank {k : Type} [Field k] {n : ℕ} (A Z J : Mat k n)
    (sa : A.IsSymm) (sz : Z.IsSymm) (ra : A.rank=2) (rz : Z.rank≤2) (sum : (A+Z).rank≤3)
    (range : J.mulVecLin.range=A.mulVecLin.ker) : (Z*J).rank<2 := by
  by_contra! big
  have ca := A.mulVecLin.finrank_range_add_finrank_ker
  have cz := Z.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun,ra] at ca
  rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun] at cz
  have inter := restrictionRank Z J
  rw [range] at inter
  have dims := Submodule.finrank_sup_add_finrank_inf_eq A.mulVecLin.ker Z.mulVecLin.ker
  have full : A.mulVecLin.ker ⊔ Z.mulVecLin.ker=⊤ := Submodule.eq_top_of_finrank_eq (by
    have ambient := Submodule.finrank_le (A.mulVecLin.ker ⊔ Z.mulVecLin.ker)
    rw [finrank_fin_fun] at ambient ⊢
    omega)
  have rankSum := (A+Z).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun,symmetric_ker_add sa sz full] at rankSum
  omega

/-- In a net of maximal rank three, two rank-two members cannot use
independent two-dimensional supports. This also gives a bounded pencil
cover unless the entire net has one common ternary support. -/
theorem rankThreeNet_lowPencils_or_commonKernel {k : Type} [Field k] [Infinite k] {n : ℕ}
    (W : Submodule k (Poly k n)) (dim : finrank k W=3) (hom : ∀ z∈W,z.IsHomogeneous 2)
    (p : W) (high : effective p.val=3) (cap : ∀ z : W,effective z.val≤3) : lowPolarPencilCover W ∨
    ∀ z : W,(quadricHessian k n p.val).mulVecLin.ker≤(quadricHessian k n z.val).mulVecLin.ker := by
  apply restrictionCoverOrSupport W dim p
  intro a low off
  let P := quadricHessian k n p.val
  let A := quadricHessian k n a.val
  have notzero : a≠0 := by rintro rfl;simp at off
  obtain ⟨J,range,killed⟩ := existsProjector A
  have strict : A.mulVecLin.ker ⊓ P.mulVecLin.ker<P.mulVecLin.ker := lt_of_le_of_ne inf_le_right
    (fun h ↦ off (h ▸ inf_le_left))
  have drop := Submodule.finrank_lt_finrank_of_lt strict
  have kerP := P.mulVecLin.finrank_range_add_finrank_ker
  have kerA := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun,quadricHessian_rank_effective (hom _ p.property),high] at kerP
  rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun,quadricHessian_rank_effective (hom _ a.property)] at kerA
  have dimR := restrictionRank P J
  rw [range] at dimR
  by_cases ra : effective a.val=2
  · apply projectedNet_lowPencils W dim a p notzero (tensorRestriction W J) killed (m:=2)
      (by change 2≤(P*J).rank;omega) (by decide) (by decide)
    intro z hz
    apply restrictedLowRank A (quadricHessian k n z.val) J (quadricHessian_spec (hom _ a.property)).1
      (quadricHessian_spec (hom _ z.property)).1 ((quadricHessian_rank_effective (hom _ a.property)).trans ra)
      (by rwa [quadricHessian_rank_effective (hom _ z.property)]) _ range
    change (quadricHessian k n a.val+quadricHessian k n z.val).rank≤3
    rw [←map_add,quadricHessian_rank_effective (hom _ (W.add_mem a.property z.property))]
    exact cap (a+z)
  · apply projectedNet_lowPencils W dim a p notzero (tensorRestriction W J) killed (m:=3)
      (by change 3≤(P*J).rank;omega) (by decide) (by decide)
    intro z hz
    have bound := Matrix.rank_mul_le_left (quadricHessian k n z.val) J
    rw [quadricHessian_rank_effective (hom _ z.property)] at bound
    change (quadricHessian k n z.val*J).rank<3
    omega

end DimensionGrowth
