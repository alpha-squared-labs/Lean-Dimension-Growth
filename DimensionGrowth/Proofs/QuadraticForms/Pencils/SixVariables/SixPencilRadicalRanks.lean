/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilIsotropicComponent
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilCommonRadical
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.MaximalHessianKernel
import Mathlib.Algebra.MvPolynomial.Funext

/-! The generic rank of a genuinely moving six-variable pencil.
Two transverse members of maximal rank have common kernel equal
to the common radical. Both kernels together are totally isotropic. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] {m : ℕ}

/-- The binary parameter map is linear, including singular members. -/
theorem matrix_combination (P : Pencil k m) (p q : Vec k 2) (a b : k) :
    P.matrix (a • p+b • q)=a • P.matrix p+b • P.matrix q := by
  ext i j
  simp [matrix]
  ring

theorem matrix_add_smul (P : Pencil k m) (p q : Vec k 2) (b : k) :
    P.matrix (p+b • q) = P.matrix p+b • P.matrix q := by simpa using P.matrix_combination p q 1 b

theorem parameterCoordinates (p q : Vec k 2) (indep : p 0*q 1-p 1*q 0 ≠ 0) (u : Vec k 2) :
    ∃ a b : k, u = a • p+b • q := by
  let A : Mat k 2 := Matrix.of fun i j ↦ ![p i,q i] j
  have unit : A.det ≠ 0 := by simpa [A,Matrix.det_fin_two,mul_comm] using indep
  obtain ⟨b,hit⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr unit)) u
  exact ⟨b 0,b 1,funext fun i ↦ by
    simpa [A,Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_comm] using (congrFun hit i).symm⟩

/-- A maximal-rank parameter can be chosen on any nonempty
principal open of the parameter plane. -/
theorem maximalMember_avoiding [Infinite k] (P : Pencil k m) (f : Poly k 2) (nf : f ≠ 0) :
    ∃ p : Vec k 2, eval p f ≠ 0 ∧ ∀ t, (P.matrix t).rank ≤ (P.matrix p).rank := by
  classical
  let ranks := Set.range (fun t ↦ (P.matrix t).rank)
  obtain ⟨r,⟨p,rfl⟩,largest⟩ := BddAbove.exists_isGreatest_of_nonempty
    (show BddAbove ranks from ⟨m,fun _ ⟨z,eq⟩ ↦ eq ▸ (P.matrix z).rank_le_card_width.trans_eq (Fintype.card_fin _)⟩)
    (Set.range_nonempty _)
  have maximal (t : Vec k 2) := largest (Set.mem_range_self (f:=fun z ↦ (P.matrix z).rank) t)
  obtain ⟨rows,cols,minor⟩ := (flagFrame_rank_iff_minor (P.matrix p) _).mp le_rfl
  let D := Matrix.of fun i j ↦ (X (0:Fin 2) : Poly k 2)*MvPolynomial.C (P.M₀ (rows i) (cols j)) +
    X 1*MvPolynomial.C (P.M₁ (rows i) (cols j))
  have value (z : Vec k 2) : eval z D.det = ((P.matrix z).submatrix rows cols).det := by
    rw [(eval z).map_det]
    congr 1
    ext i j
    change eval z (X 0*MvPolynomial.C _+X 1*MvPolynomial.C _) =
      z 0*P.M₀ (rows i) (cols j)+z 1*P.M₁ (rows i) (cols j)
    simp
  have nd : D.det ≠ 0 := fun zero ↦ minor ((value p).symm.trans (zero ▸ map_zero _))
  obtain ⟨z,hit⟩ : ∃ z : Vec k 2, eval z (f*D.det) ≠ 0 := by
    by_contra! miss
    exact mul_ne_zero nf nd (MvPolynomial.funext fun z ↦ (miss z).trans (map_zero _).symm)
  rw [map_mul,value] at hit
  exact ⟨z,left_ne_zero_of_mul hit,fun t ↦ (maximal t).trans ((flagFrame_rank_iff_minor _ _).mpr
    ⟨rows,cols,right_ne_zero_of_mul hit⟩)⟩

@[expose] def parameterDetPolynomial (p : Vec k 2) : Poly k 2 :=
  MvPolynomial.C (p 0)*X 1-MvPolynomial.C (p 1)*X 0

theorem eval_parameterDetPolynomial (p q : Vec k 2) :
    eval q (parameterDetPolynomial p)=p 0*q 1-p 1*q 0 := by simp [parameterDetPolynomial]

theorem parameterDetPolynomial_ne_zero {p : Vec k 2} (np : p ≠ 0) : parameterDetPolynomial p ≠ 0 := by
  intro h
  have a := eval_parameterDetPolynomial p ![0,1]
  have b := eval_parameterDetPolynomial p ![1,0]
  rw [h,map_zero] at a b
  apply np
  funext i
  fin_cases i
  · simpa using a.symm
  · simpa using b.symm

/-- Two independent parameters attain the same maximal rank. -/
theorem independentMaximalMembers [Infinite k] (P : Pencil k m) (minimum : P.minRank 3) :
    ∃ p q : Vec k 2, p 0*q 1-p 1*q 0 ≠ 0 ∧
      (P.matrix p).rank = (P.matrix q).rank ∧ ∀ t, (P.matrix t).rank ≤ (P.matrix p).rank := by
  obtain ⟨p,_,mp⟩ := P.maximalMember_avoiding 1 one_ne_zero
  have np : p ≠ 0 := by
    rintro rfl
    have bound := (minimum ![1,0] (fun h ↦ by simpa using congrFun h 0)).trans (mp _)
    simp [matrix] at bound
  obtain ⟨q,sep,mq⟩ := P.maximalMember_avoiding _ (parameterDetPolynomial_ne_zero np)
  exact ⟨p,q,(eval_parameterDetPolynomial p q).symm.trans_ne sep,(mq p).antisymm (mp q),mp⟩

/-- For independent maximal parameters all pairings on the sum of
the two kernels vanish for every member. Their intersection is the
common radical of the entire pencil. -/
theorem maximalKernelPair [Infinite k] (P : Pencil k m) (p q : Vec k 2)
    (indep : p 0*q 1-p 1*q 0 ≠ 0) (same : (P.matrix p).rank=(P.matrix q).rank)
    (maximal : ∀ t, (P.matrix t).rank ≤ (P.matrix p).rank) :
    let U := (P.matrix p).mulVecLin.ker
    let V := (P.matrix q).mulVecLin.ker
    U ⊓ V=P.commonRadical ∧ ∀ t w, w ∈ U ⊔ V → quad (P.matrix t) w = 0 := by
  intro U V
  have sym (t : Vec k 2) : (P.matrix t).IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  have tangent (a : Vec k 2) (maxa : ∀ t, (P.matrix t).rank ≤ (P.matrix a).rank) (t : Vec k 2)
      (x : Vec k m) (hx : (P.matrix a) *ᵥ x=0) : x ⬝ᵥ (P.matrix t) *ᵥ x=0 := by
    apply symmetricPencil_kernelPair _ _ (sym a) _ hx hx
    intro b
    rw [←P.matrix_add_smul]
    exact maxa _
  constructor
  · ext x
    rw [commonRadical,Submodule.mem_iInf]
    refine ⟨fun ⟨hp,hq⟩ t ↦ ?_,fun h ↦ ⟨h p,h q⟩⟩
    obtain ⟨a,b,rfl⟩ := parameterCoordinates p q indep t
    change (P.matrix _) *ᵥ x = 0
    rw [P.matrix_combination,add_mulVec,smul_mulVec,smul_mulVec,show (P.matrix p) *ᵥ x=0 from hp,
      show (P.matrix q) *ᵥ x=0 from hq,smul_zero,smul_zero,add_zero]
  · intro t w hw
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
    have cross : x ⬝ᵥ (P.matrix t) *ᵥ y=0 := by
      obtain ⟨a,b,rfl⟩ := parameterCoordinates p q indep t
      simp only [P.matrix_combination,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
      rw [(sym p).dotProduct_mulVec_comm,show (P.matrix p) *ᵥ x=0 from hx,show (P.matrix q) *ᵥ y=0 from hy]
      simp
    change (x+y) ⬝ᵥ (P.matrix t) *ᵥ (x+y) = 0
    rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,tangent p maximal t x hx,
      tangent q (fun s ↦ (maximal s).trans_eq same) t y hy,cross,(sym t).dotProduct_mulVec_comm (x:=y) (y:=x),cross]
    simp

theorem hasIsotropicFour_of_largeSpace (P : Pencil k m) (W : Submodule k (Vec k m))
    (large : 4 ≤ finrank k W) (iso : ∀ t w, w ∈ W → quad (P.matrix t) w=0) : P.hasIsotropicFour := by
  obtain ⟨f,ind⟩ := exists_linearIndependent_of_le_finrank large
  let g := W.subtype ∘ f
  let U := Submodule.span k (Set.range g)
  have dim : finrank k U=4 := (finrank_span_eq_card (ind.map' W.subtype W.ker_subtype)).trans (Fintype.card_fin _)
  have sub : U ≤ W := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact (f i).property)
  exact ⟨U,dim,fun t w hw ↦ iso t w (sub hw)⟩

/-- After excluding the regular and four-space cases, a rank-four
pencil has a one-dimensional common radical, and a rank-five pencil
has trivial common radical. No other generic rank survives. -/
theorem six_movingRadicalRanks [Infinite k] (P : Pencil k 6) (minimum : P.minRank 3)
    (moving : ¬ P.regularModRadical) (noFour : ¬P.hasIsotropicFour) :
    ∃ p : Vec k 2, (∀ t, (P.matrix t).rank ≤ (P.matrix p).rank) ∧
      (((P.matrix p).rank = 4 ∧ finrank k P.commonRadical = 1) ∨
       ((P.matrix p).rank = 5 ∧ finrank k P.commonRadical = 0)) := by
  obtain ⟨p,q,indep,same,maximal⟩ := P.independentMaximalMembers minimum
  have np : p ≠ 0 := fun h ↦ indep (by simp [h])
  obtain ⟨inter,iso⟩ := P.maximalKernelPair p q indep same maximal
  let U := (P.matrix p).mulVecLin.ker
  let V := (P.matrix q).mulVecLin.ker
  have small : finrank k (U ⊔ V : Submodule k (Vec k 6)) < 4 :=
    lt_of_not_ge fun large ↦ noFour (P.hasIsotropicFour_of_largeSpace _ large iso)
  have inc : P.commonRadical ≤ U := inter ▸ inf_le_left
  have strict : P.commonRadical < U := lt_of_le_of_ne inc fun eq ↦ moving ⟨p,np,fun x ↦ by
    change x ∈ U ↔ ∀ u, x ∈ (P.matrix u).mulVecLin.ker
    rw [←eq,commonRadical,Submodule.mem_iInf]⟩
  have less := Submodule.finrank_lt_finrank_of_lt strict
  have sum := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [show U ⊓ V=P.commonRadical from inter] at sum
  have dp := (P.matrix p).mulVecLin.finrank_range_add_finrank_ker
  have dq := (P.matrix q).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at dp dq
  change (P.matrix p).rank+finrank k U=6 at dp
  change (P.matrix q).rank+finrank k V=6 at dq
  rw [←same] at dq
  have arithmetic {r f j l u : ℕ} (a : r+j=6) (b : r+l=6) (c : u<4) (d : f<j) (e : u+f=j+l) :
      (r=4 ∧ f=1) ∨ (r=5 ∧ f=0) := by omega
  exact ⟨p,maximal,arithmetic dp dq small less sum⟩

end DimensionGrowth.Pencil
