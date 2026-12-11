/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.AmbientCurveJets
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.DescentHeight
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.Algebra.MvPolynomial.Units
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! A nondegenerate integral curve of degree at most six in projective
three-space has at most four geometric singular points. A plane through
three marks and a quadric through five marks and three further points
give the two intersection bounds needed in the classification for a spanning singular component. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

private theorem coordinatePiece_rank (I : Ideal (Poly k n)) (r : ℕ) :
    let H := homogeneousSubmodule (Fin n) k r
    let f := (Ideal.Quotient.mkₐ k I).toLinearMap.comp H.subtype
    hilbertFunction I r+finrank k f.ker=finrank k H := by
  let H := homogeneousSubmodule (Fin n) k r
  let f := (Ideal.Quotient.mkₐ k I).toLinearMap.comp H.subtype
  have range : f.range=H.map (Ideal.Quotient.mkₐ k I).toLinearMap :=
    (LinearMap.range_comp _ _).trans (congrArg (Submodule.map _) H.range_subtype)
  have eq := f.finrank_range_add_finrank_ker
  rwa [range] at eq

private theorem full_coordinatePiece (I : Ideal (Poly k n)) {r : ℕ}
    (free : ∀ F∈I,F.IsHomogeneous r → F=0) :
    hilbertFunction I r=finrank k (homogeneousSubmodule (Fin n) k r) := by
  let H := homogeneousSubmodule (Fin n) k r
  let f := (Ideal.Quotient.mkₐ k I).toLinearMap.comp H.subtype
  have ker : f.ker=⊥ := eq_bot_iff.mpr fun p hp ↦
    show p=0 from Subtype.ext (free _ (Ideal.Quotient.eq_zero_iff_mem.mp hp) p.property)
  have dim := coordinatePiece_rank I r
  change hilbertFunction I r+finrank k f.ker=finrank k H at dim
  rw [ker,finrank_bot,add_zero] at dim
  exact dim

theorem projectiveIdeal_hilbertZero (I : Ideal (Poly k n)) (prime : IsProjectiveIdeal I) :
    hilbertFunction I 0=1 := by
  have free (F : Poly k n) (hF : F∈I) (hom : F.IsHomogeneous 0) : F=0 := by
    have constant := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hom.totalDegree_le)
    by_contra nonzero
    have nz : F.coeff 0≠0 := fun z ↦ nonzero (constant.trans (by rw [z,map_zero]))
    exact prime.2.1.ne_top (I.eq_top_of_isUnit_mem hF (constant ▸ nz.isUnit.map C))
  rw [full_coordinatePiece I free,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,Fintype.card_fin]
  exact Nat.multichoose_zero_right _

theorem nondegenerateSpaceCurve_hilbertOne (I : Ideal (Poly k 4))
    (spans : ∀ L∈I,L.IsHomogeneous 1 → L=0) : hilbertFunction I 1=4 := by
  rw [full_coordinatePiece I spans,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,Fintype.card_fin,Nat.multichoose_eq]
  decide

private theorem same_coordinatePiece (I J : Ideal (Poly k n)) {r : ℕ}
    (same : ∀ F : Poly k n,F.IsHomogeneous r → (F∈I ↔ F∈J)) :
    hilbertFunction I r=hilbertFunction J r := by
  let H := homogeneousSubmodule (Fin n) k r
  let f (L : Ideal (Poly k n)) := (Ideal.Quotient.mkₐ k L).toLinearMap.comp H.subtype
  have ker : (f I).ker=(f J).ker := by
    ext p
    exact Ideal.Quotient.eq_zero_iff_mem.trans ((same p.val p.property).trans Ideal.Quotient.eq_zero_iff_mem.symm)
  have left := coordinatePiece_rank I r
  have right := coordinatePiece_rank J r
  change hilbertFunction I r+finrank k (f I).ker=finrank k H at left
  change hilbertFunction J r+finrank k (f J).ker=finrank k H at right
  rw [ker] at left
  omega

theorem quadric_irreducible_in_nondegenerate_ideal (I : Ideal (Poly k n))
    (prime : IsProjectiveIdeal I) (spans : ∀ L∈I,L.IsHomogeneous 1 → L=0)
    {Q : Poly k n} (mem : Q∈I) (hom : Q.IsHomogeneous 2) (nz : Q≠0) : Irreducible Q := by
  have noLinear (g : Poly k n) (hg : g∈I) (d : g.totalDegree=1) : False := by
    have zero := spans _ (prime.1 g hg 1) (homogeneousComponent_mem 1 g)
    have top := sum_homogeneousComponent g
    rw [d,Finset.sum_range_succ,Finset.sum_range_one,homogeneousComponent_zero,zero,add_zero] at top
    have eq := congrArg totalDegree top
    rw [totalDegree_C,d] at eq
    omega
  refine ⟨fun unit ↦ prime.2.1.ne_top (I.eq_top_of_isUnit_mem mem unit),?_⟩
  intro a b factor
  by_contra! nonunits
  have np : a*b≠0 := factor ▸ nz
  have na := left_ne_zero_of_mul np
  have nb := right_ne_zero_of_mul np
  have da : a.totalDegree≠0 := fun z ↦ nonunits.1 ((isUnit_iff_totalDegree_eq_zero na).mpr z)
  have db : b.totalDegree≠0 := fun z ↦ nonunits.2 ((isUnit_iff_totalDegree_eq_zero nb).mpr z)
  have deg := totalDegree_mul_of_isDomain na nb
  rw [←factor,hom.totalDegree nz] at deg
  exact (prime.2.1.mem_or_mem (factor ▸ mem)).elim
    (fun ha ↦ noLinear a ha (by omega)) (fun hb ↦ noLinear b hb (by omega))

/-- A nondegenerate integral space curve of degree at least five is
contained in at most one independent quadric. Two independent quadrics
containing it would give a proper intersection of degree four. -/
theorem spaceCurve_quadrics_hilbertLower (I : Ideal (Poly k 4)) {δ : ℕ}
    (prime : IsProjectiveIdeal I) (degree : DimDegree I 1 δ) (large : 5≤δ)
    (spans : ∀ L∈I,L.IsHomogeneous 1 → L=0) : 9≤hilbertFunction I 2 := by
  by_cases existsQ : ∃ Q∈I,Q.IsHomogeneous 2 ∧ Q≠0
  · obtain ⟨Q,mem,hom,nz⟩ := existsQ
    let J := Ideal.span {Q}
    have incl : J≤I := (I.span_singleton_le_iff_mem).mpr mem
    have primeJ := projectiveIdeal_of_irreducibleForm (N:=3) hom
      (quadric_irreducible_in_nondegenerate_ideal I prime spans mem hom nz) (by decide)
    have degreeJ := hypersurface_dimDegree (d:=2) hom nz (by decide)
    have pieces (F : Poly k 4) (hf : F.IsHomogeneous 2) : F∈I ↔ F∈J := by
      refine ⟨fun hF ↦ ?_,fun hf ↦ incl hf⟩
      by_contra proper
      have cut := section_dimDegree (d:=1) J primeJ degreeJ hf proper (by decide)
      have sub : J ⊔ Ideal.span {F}≤I := sup_le incl (I.span_singleton_le_iff_mem.mpr hF)
      have small := degree_le_of_ideal_le sub cut degree
      omega
    rw [same_coordinatePiece I J pieces]
    have eq := hypersurface_hilbertFunction (N:=3) hom nz 2 (by decide)
    change hilbertFunction J 2+1=10 at eq
    omega
  · rw [full_coordinatePiece I (fun F hF hf ↦ by
      by_contra nz
      exact existsQ ⟨F,hF,hf,nz⟩),TauCeti.finrank_homogeneousSubmodule_eq_multichoose,Fintype.card_fin,Nat.multichoose_eq]
    decide

/-- A nontrivial degree-one coordinate piece guarantees infinitely
many geometric points of a projective integral scheme. Over an
algebraically closed field this follows by prime avoidance on the cone. -/
theorem projectivePoints_infinite_of_hilbertOne [IsAlgClosed k] (I : Ideal (Poly k n))
    (prime : IsProjectiveIdeal I) (rank : 1<hilbertFunction I 1) : (idealPoints I).Infinite := by
  classical
  intro finite
  let S := finite.toFinset
  have separate (q : S) : ∃ L : Poly k n,L.IsHomogeneous 1 ∧ L∉I ∧ eval q.val.rep L=0 := by
    have inside : q.val∈idealPoints I := finite.mem_toFinset.mp q.property
    obtain ⟨L,h,nz,van⟩ := exists_form_through_of_card_lt_hilbert I {q.val}
      (fun x ↦ by rw [Finset.mem_singleton.mp x.property]; exact inside) (by simpa using rank)
    exact ⟨L,h,nz,van ⟨q.val,Finset.mem_singleton_self _⟩⟩
  choose L hom nonzero van using separate
  obtain ⟨i,ni⟩ := prime.2.2
  have product : X i*(∏ q : S,L q)∈vanishingIdeal k (zeroLocus k I) := by
    intro x hx
    change eval x (X i*_) =0
    rw [map_mul,eval_X,map_prod]
    by_cases z : x=0
    · simp [z]
    let p := Projectivization.mk k x z
    obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep k x z
    change (a:k) • x=p.rep at rep
    have on : p∈idealPoints I := by
      change p.rep∈zeroLocus k I
      rw [←rep]
      exact homogeneous_zeroLocus_smul I prime.1 hx (a:k)
    let q : S := ⟨p,finite.mem_toFinset.mpr on⟩
    have v := van q
    change eval p.rep (L q)=0 at v
    rw [←rep,(hom q).eval_smul] at v
    exact mul_eq_zero.mpr (.inr (Finset.prod_eq_zero (Finset.mem_univ q)
      ((mul_eq_zero.mp v).resolve_left (pow_ne_zero _ a.ne_zero))))
  rw [vanishingIdeal_zeroLocus_eq_radical,prime.2.1.radical] at product
  let _ : I.IsPrime := prime.2.1
  obtain ⟨q,_,h⟩ := Ideal.IsPrime.prod_mem_iff.mp ((prime.2.1.mem_or_mem product).resolve_left ni)
  exact nonzero q h

/-- Five distinct singular points on a nondegenerate integral space
curve force degree at least seven. The three extra points used in the
quadric intersection may be chosen on any such curve. -/
theorem spaceCurve_fiveSingular_degree [IsAlgClosed k] (I : Ideal (Poly k 4)) {δ : ℕ}
    (prime : IsProjectiveIdeal I) (degree : DimDegree I 1 δ)
    (spans : ∀ L∈I,L.IsHomogeneous 1 → L=0) (T : Finset (Point k 4))
    (size : T.card=5) (onT : ∀ q∈T,q∈idealPoints I)
    (singular : ∀ q∈T,3≤finrank k (curveConeTangent I q.rep)) : 7≤δ := by
  classical
  have rank := nondegenerateSpaceCurve_hilbertOne I spans
  obtain ⟨A,subA,sizeA⟩ := Finset.exists_subset_card_eq (show 3≤T.card by omega)
  have linear := curve_markedPoint_bezout I prime degree (r:=1) (by decide) A A.attach
    (fun x ↦ onT _ (subA x.property)) (fun j ↦ singular _ (subA j.val.property)) (by omega)
  rw [Finset.card_attach,sizeA,one_mul] at linear
  have quadratic := spaceCurve_quadrics_hilbertLower I prime degree (by omega) spans
  have infinite := projectivePoints_infinite_of_hilbertOne I prime (by omega)
  obtain ⟨E,finE,subT,onE,cardE⟩ := infinite.exists_superset_ncard_eq (s:=(T:Set _))
    (fun q h ↦ onT q h) T.finite_toSet (k:=8) (by simpa using (show T.card≤8 by omega))
  let S := finE.toFinset
  have eight : S.card=8 := (Set.ncard_eq_toFinset_card _ finE).symm.trans cardE
  have incl (q) (hq : q∈T) : q∈S := finE.mem_toFinset.mpr (subT hq)
  let marks := T.subtype (·∈S)
  have five : marks.card=5 := (Finset.card_subtype _ T).trans ((congrArg Finset.card
    (Finset.filter_true_of_mem incl)).trans size)
  have cap := curve_markedPoint_bezout I prime degree (r:=2) (by decide) S marks
    (fun x ↦ onE (finE.mem_toFinset.mp x.property)) (fun j ↦ singular _ (Finset.mem_subtype.mp j.property))
    (by omega)
  omega

/-- The actual set of geometric points whose cone tangent has
dimension at least three is finite of cardinality at most four. -/
theorem spaceCurve_lowDegree_singularPointCount [IsAlgClosed k] (I : Ideal (Poly k 4)) {δ : ℕ}
    (prime : IsProjectiveIdeal I) (degree : DimDegree I 1 δ) (small : δ≤6)
    (spans : ∀ L∈I,L.IsHomogeneous 1 → L=0) :
    let Z := {q∈idealPoints I | 3≤finrank k (curveConeTangent I q.rep)}
    Z.Finite ∧ Z.ncard≤4 := by
  classical
  let Z := {q∈idealPoints I | 3≤finrank k (curveConeTangent I q.rep)}
  have exclude (T : Finset (Point k 4)) (inside : (T:Set _)⊆Z) (size : T.card=5) : False := by
    have le := spaceCurve_fiveSingular_degree I prime degree spans T size
      (fun q h ↦ (inside h).1) (fun q h ↦ (inside h).2)
    omega
  have finite : Z.Finite := by
    by_contra infinite
    obtain ⟨T,inside,size⟩ := Set.Infinite.exists_subset_card_eq infinite 5
    exact exclude T inside size
  refine ⟨finite,?_⟩
  by_contra! tooMany
  have five : 5≤finite.toFinset.card := (show 5≤Z.ncard from tooMany).trans_eq (Set.ncard_eq_toFinset_card _ _)
  obtain ⟨T,sub,size⟩ := Finset.exists_subset_card_eq five
  exact exclude T (fun _ h ↦ finite.mem_toFinset.mp (sub h)) size

end DimensionGrowth
