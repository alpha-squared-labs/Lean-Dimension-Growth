/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Uniform complexity for original cubic Hessian rank strata outside
a geometric linear space. All minors are in the original coordinates. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Each Hessian rank test is a polynomial in the original coordinates. -/
def hessianMinorPolynomial {k : Type} [Field k] {n r : ℕ} (F : Poly k n)
    (u v : Fin r ↪ Fin n) : Poly k n :=
  (Matrix.of fun i j ↦ pderiv (u i) (pderiv (v j) F)).det

theorem eval_hessianMinorPolynomial {k : Type} [Field k] {n r : ℕ} (F : Poly k n)
    (u v : Fin r ↪ Fin n) (x : Vec k n) :
    eval x (hessianMinorPolynomial F u v) = ((hessian F x).submatrix u v).det :=
  (eval x).map_det _

/-- The complement of the rank-at-least-`r` open is cut out by all order-`r`
minors over the coefficient field, in every characteristic. -/
theorem hessianRankGe_complement_algebraic {k : Type} [Field k] {n : ℕ}
    (F : Poly k n) (r : ℕ) : algebraicSet {x | r ≤ (hessian F x).rank}ᶜ := by
  refine Set.Subset.antisymm ?_ (zeroLocus_vanishingIdeal_le _)
  intro x hx high
  obtain ⟨u,v,nz⟩ := (flagFrame_rank_iff_minor _ r).mp high
  apply nz
  rw [← eval_hessianMinorPolynomial]
  apply hx
  intro y hy
  change eval y (hessianMinorPolynomial F u v) = 0
  rw [eval_hessianMinorPolynomial]
  by_contra nonzero
  exact hy ((flagFrame_rank_iff_minor _ r).mpr ⟨u,v,nonzero⟩)

theorem hessianRankLt_complexity (n r : ℕ) : ∃ b, ∀ (k : Type) [Field k] (F : Poly k n), F.IsHomogeneous 3 →
    complexity {h | (hessian F h).rank<r} b := by
  classical
  let I := (Fin r ↪ Fin n) × (Fin r ↪ Fin n)
  let d := Fintype.card I+r
  refine ⟨n+d+1,?_⟩
  intro k _ F hom
  let P (u : I) := hessianMinorPolynomial F u.1 u.2
  let κ := Fintype.equivFin I
  let U : Chart k n := ⟨List.ofFn (P ∘ κ.symm),[]⟩
  have value (u : I) (h) : eval h (P u)=((hessian F h).submatrix u.1 u.2).det :=
    eval_hessianMinorPolynomial F u.1 u.2 h
  have deg (u : I) : (P u).totalDegree ≤ r := by
    have bd (i j : Fin r) : (pderiv (u.1 i) (pderiv (u.2 j) F)).totalDegree ≤ 1 :=
      (show (pderiv (u.1 i) (pderiv (u.2 j) F)).IsHomogeneous 1 from hom.pderiv.pderiv).totalDegree_le
    simpa only [P,hessianMinorPolynomial,Fintype.card_fin,mul_one,one_mul] using totalDegree_det_le (M:=Matrix.of fun i j : Fin r ↦
      pderiv (u.1 i) (pderiv (u.2 j) F)) bd
  have bounds : U.bounded d := by
    refine ⟨by simp [U,d],?_⟩
    intro g hg
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (show g∈List.ofFn (P ∘ κ.symm) by simpa [U] using hg)
    exact (deg _).trans (Nat.le_add_left ..)
  have eq : {h | (hessian F h).rank<r}=U.carrier := by
    ext h
    rw [show h∈U.carrier ↔ ∀ j,eval h (P (κ.symm j))=0 by simp [U,Chart.carrier]]
    change (hessian F h).rank<r ↔ _
    rw [←not_le,flagFrame_rank_iff_minor]
    constructor
    · intro low j
      by_contra ne
      exact low ⟨(κ.symm j).1,(κ.symm j).2,(value _ h) ▸ ne⟩
    · rintro all ⟨p,q,nz⟩
      have z := all (κ (p,q))
      rw [κ.symm_apply_apply,value] at z
      exact nz z
  exact eq ▸ Chart.complexity_carrier bounds

theorem oppositeRankStrata_complexity (n m : ℕ) : ∃ b, ∀ (k : Type) [Field k] (F : Poly k n)
    (E : Submodule k (Vec k n)), F.IsHomogeneous 3 → complexity {h | h∉E ∧ (hessian F h).rank=m} b := by
  obtain ⟨a,low⟩ := hessianRankLt_complexity n m
  obtain ⟨b,high⟩ := hessianRankLt_complexity n (m+1)
  obtain ⟨d,complement⟩ := constructibleComplement_bound n a
  obtain ⟨e,off⟩ := constructibleComplement_bound n (n+(n+1)+1)
  let t := b+d+b*d
  refine ⟨e+t+e*t,?_⟩
  intro k _ F E hom
  have rank := (high k F hom).inter (complement k _ (low k F hom))
  have combined := (off k E (quadricZeroCentre_linearSpace_complexity E)).inter rank
  exact (show {h | h∉E ∧ (hessian F h).rank=m} = (E:Set _)ᶜ ∩
    ({h | (hessian F h).rank<m+1} ∩ {h | (hessian F h).rank<m}ᶜ) by
      ext h
      change (h∉E ∧ (hessian F h).rank=m) ↔ h∉E ∧ (hessian F h).rank<m+1 ∧ ¬ (hessian F h).rank<m
      apply and_congr_right
      intro _
      omega) ▸ combined

/-- The joint exceptional displacements of ranks zero, one and two can
be presented by all cubic Hessian minors of order three. -/
theorem oppositeLowRank_complexity (n : ℕ) : ∃ b, ∀ (k : Type) [Field k]
    (F : Poly k n) (E : Submodule k (Vec k n)), F.IsHomogeneous 3 →
    complexity {h | h∉E ∧ (hessian F h).rank≤2} b := by
  obtain ⟨a,low⟩ := hessianRankLt_complexity n 3
  obtain ⟨d,off⟩ := constructibleComplement_bound n (n+(n+1)+1)
  refine ⟨d+a+d*a,?_⟩
  intro k _ F E hom
  have base := (off k E (quadricZeroCentre_linearSpace_complexity E)).inter (low k F hom)
  convert base using 1
  ext h
  change (_ ∧ _≤2) ↔ (_ ∧ _<3)
  simp only [Nat.lt_succ_iff,Set.mem_compl_iff,SetLike.mem_coe]

end DimensionGrowth
