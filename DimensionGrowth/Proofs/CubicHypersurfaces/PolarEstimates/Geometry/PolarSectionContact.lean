/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.Polynomials.HomogeneousProportionalityDimension
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarJacobianGraphs
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Contact of an arbitrary hyperplane with a quadratic-cubic complete
intersection. If its fixed nonzero normal v is a linear combination of
the two gradients, the two Cramer numerators are scalar multiples of the
Jacobian minors. They have degree two and one, respectively. The common
zeros of the cubic minors are the original singular points. -/

public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

private theorem pairSingular_gradientMinors (Q F : Poly k n) (x : Vec k n) :
    x∈singularCI ![Q,F] ↔ eval x Q=0 ∧ eval x F=0 ∧ ∀ i,eval x (gradientMinor Q F i)=0 := by
  rw [←pairSingularChart_carrier]
  simp [pairSingularChart,Chart.carrier]

private theorem gradientMinor_homogeneous {Q F : Poly k n} {a b : ℕ} (q : Q.IsHomogeneous (a+1))
    (f : F.IsHomogeneous (b+1)) (i : Fin (n*n)) : (gradientMinor Q F i).IsHomogeneous (a+b) :=
  (q.pderiv.mul f.pderiv).sub (q.pderiv.mul f.pderiv)

/-- At a regular point of the pair, a singular hyperplane section has
its normal in the span of the two gradients. -/
theorem polarSection_regularNormal (Q F : Poly k n) (v x : Vec k n)
    (rank : (jacobian ![Q,F,linForm v] x).rank<3) (full : ¬(jacobian ![Q,F] x).rank<2) :
    ∃ a b : k, a • gradientAt Q x + b • gradientAt F x=v := by
  let A := jacobian (![Q,F] : Fin 2 → Poly k n) x
  let B := jacobian (![Q,F,linForm v] : Fin 3 → Poly k n) x
  have criterion {r : ℕ} (M : Matrix (Fin r) (Fin n) k) : LinearIndependent k M.row ↔ r=M.rank := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,M.finrank_span_range_row,Fintype.card_fin]
  have cap := A.rank_le_card_height
  simp only [Fintype.card_fin] at cap
  have ind : LinearIndependent k A.row := (criterion A).mpr (by change ¬A.rank<2 at full; omega)
  have rows : B.row=Fin.snoc A.row v := by
    funext i j
    fin_cases i
    · rfl
    · rfl
    · change eval x (pderiv j (linForm v))=v j
      rw [pderiv_linForm,eval_C]
  have member : v∈Submodule.span k (Set.range A.row) := by
    by_contra out
    have eq := (criterion B).mp (rows ▸ ind.finSnoc out)
    change B.rank<3 at rank
    omega
  obtain ⟨c,eq⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp member
  refine ⟨c 0,c 1,?_⟩
  change c 0 • A.row 0 + c 1 • A.row 1=v
  simpa only [Fin.sum_univ_two] using eq

/-- On every additional closed homogeneous locus, a fixed hyperplane's
singular section has dimension at most one above the part already
singular in the quadratic-cubic pair on that hyperplane. This holds over
an algebraically closed field in every characteristic. -/
theorem polarSection_contactCut_dimension [IsAlgClosed k] {Q F : Poly k n} (q : Q.IsHomogeneous 2)
    (f : F.IsHomogeneous 3) (v : Vec k n) (nv : v≠0) (G : Set (Poly k n))
    (graded : ∀ g∈G, ∃ t, g.IsHomogeneous t) {d : ℕ}
    (dim : dimAtMost {x∈zeroLocus k (Ideal.span G) | x∈singularCI ![Q,F] ∧ eval x (linForm v)=0} d) :
    dimAtMost (zeroLocus k (Ideal.span G) ∩ singularCI ![Q,F,linForm v]) (d+1:ℕ) := by
  let L := linForm v
  let E := insert Q (insert F (insert L G))
  let U := gradientMinor Q F
  let A := gradientMinor L F
  let B := gradientMinor Q L
  have hL : L.IsHomogeneous 1 := IsHomogeneous.sum _ _ 1 fun i _ ↦ isHomogeneous_C_mul_X _ i
  have hE : ∀ g∈E, ∃ t, g.IsHomogeneous t := by
    rintro g (rfl|rfl|rfl|hg)
    · exact ⟨2,q⟩
    · exact ⟨3,f⟩
    · exact ⟨1,hL⟩
    · exact graded g hg
  have base (x : Vec k n) : (∀ g∈E, eval x g=0) ↔
       eval x Q=0 ∧ eval x F=0 ∧ eval x L=0 ∧ x∈zeroLocus k (Ideal.span G) := by
    rw [zeroLocus_span]
    change (∀ g∈E, eval x g=0) ↔ _ ∧ _ ∧ _ ∧ ∀ g∈G,eval x g=0
    simp only [E,Set.forall_mem_insert]
  have zeroDim : dimAtMost {x | (∀ g∈E, eval x g=0) ∧ ∀ i,eval x (U i)=0} d := dimAtMost_subset (by
    rintro x ⟨input,minors⟩
    obtain ⟨qx,fx,lx,member⟩ := (base x).mp input
    exact ⟨member,(pairSingular_gradientMinors ..).mpr ⟨qx,fx,minors⟩,lx⟩) dim
  have da := homogeneousProportionality_dimension E hE U A (r:=1) (a:=2) (by decide)
    (gradientMinor_homogeneous (a:=1) (b:=2) q f) (gradientMinor_homogeneous (a:=0) (b:=2) hL f) zeroDim
  have db := homogeneousProportionality_dimension E hE U B (r:=2) (a:=1) (by decide)
    (gradientMinor_homogeneous (a:=1) (b:=2) q f) (gradientMinor_homogeneous (a:=1) (b:=0) q hL) zeroDim
  apply dimAtMost_subset _ (dimAtMost_union da db)
  rintro x ⟨onG,on⟩
  have input := (base x).mpr ⟨on.1 0,on.1 1,on.1 2,onG⟩
  by_cases rank : (jacobian ![Q,F] x).rank<2
  · have pair : x∈singularCI ![Q,F] := ⟨by simpa [Fin.forall_fin_succ] using And.intro (on.1 0) (on.1 1),rank⟩
    have van := ((pairSingular_gradientMinors ..).mp pair).2.2
    exact Or.inl ⟨input,0,fun i ↦ (van i).trans (zero_mul _).symm⟩
  obtain ⟨a,b,rep⟩ := polarSection_regularNormal Q F v x on.2 rank
  have co (j : Fin n) : v j=a*eval x (pderiv j Q)+b*eval x (pderiv j F) := (congrFun rep j).symm
  by_cases nz : a≠0
  · refine Or.inl ⟨input,a⁻¹,fun i ↦ ?_⟩
    have cramer : eval x (A i)=a*eval x (U i) := by
      simp only [A,U,gradientMinor,L,pderiv_linForm,map_sub,map_mul,eval_C,co]
      ring
    rw [cramer,←mul_assoc,inv_mul_cancel₀ nz,one_mul]
  have nb : b≠0 := by rintro rfl; apply nv; simpa [not_ne_iff.mp nz] using rep.symm
  refine Or.inr ⟨input,b⁻¹,fun i ↦ ?_⟩
  have cramer : eval x (B i)=b*eval x (U i) := by
    simp only [B,U,gradientMinor,L,pderiv_linForm,map_sub,map_mul,eval_C,co]
    ring
  rw [cramer,←mul_assoc,inv_mul_cancel₀ nb,one_mul]

/-- A positive-dimensional projective contact locus contained in a
closed homogeneous locus has a nonzero point of the original singular
locus in that same locus and hyperplane. -/
theorem polarSection_contact_meets_singular [IsAlgClosed k] {Q F : Poly k n} (q : Q.IsHomogeneous 2)
    (f : F.IsHomogeneous 3) (v : Vec k n) (nv : v≠0) (G : Set (Poly k n))
    (graded : ∀ g∈G, ∃ t, g.IsHomogeneous t)
    (large : ¬dimAtMost (zeroLocus k (Ideal.span G) ∩ singularCI ![Q,F,linForm v]) 1) :
    ∃ x∈zeroLocus k (Ideal.span G), x≠0 ∧ x∈singularCI ![Q,F] ∧ eval x (linForm v)=0 := by
  by_contra! all
  apply large (polarSection_contactCut_dimension q f v nv G graded (d:=0) ?_)
  apply dimAtMost_subset _ (dimAtMost_zero_of_finite (Set.finite_singleton (0 : Vec k n)))
  rintro x ⟨member,pair,cut⟩
  change x=0
  by_contra nz
  exact all x member nz pair cut

/-- Uniformly for all nonzero normals, an original singular cone of
dimension d gives a sectional singular cone of dimension at most d+1.
In particular smooth projective intersections give at most isolated
projective contact; isolated projective singularities give at most
one-dimensional projective contact. -/
theorem polarSection_arbitraryContact_dimension [IsAlgClosed k] {Q F : Poly k n}
    (q : Q.IsHomogeneous 2) (f : F.IsHomogeneous 3) (v : Vec k n) (nv : v≠0) {d : ℕ}
    (dim : dimAtMost (singularCI ![Q,F]) d) : dimAtMost (singularCI ![Q,F,linForm v]) (d+1:ℕ) := by
  have bound := polarSection_contactCut_dimension q f v nv ∅ (by simp) (d:=d)
    (dimAtMost_subset (fun _ h ↦ h.2.1) dim)
  simpa using bound

/-- The singular locus of a pair of homogeneous forms of degrees two
and three is closed under every scalar dilation. -/
theorem polarPair_singular_smul {Q F : Poly k n} (q : Q.IsHomogeneous 2) (f : F.IsHomogeneous 3)
    (c : k) (x : Vec k n) (on : x∈singularCI ![Q,F]) : c • x∈singularCI ![Q,F] := by
  obtain ⟨qx,fx,minors⟩ := (pairSingular_gradientMinors ..).mp on
  apply (pairSingular_gradientMinors ..).mpr
  refine ⟨(q.eval_smul c x).trans (by rw [qx,mul_zero]),(f.eval_smul c x).trans (by rw [fx,mul_zero]),?_⟩
  intro i
  rw [(gradientMinor_homogeneous (a:=1) (b:=2) q f i).eval_smul,minors,mul_zero]

end DimensionGrowth
