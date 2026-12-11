/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilDirections
import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles
import Mathlib.FieldTheory.Separable
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! The transverse axis selected for the ruled affine cubic estimate has three distinct
geometric points at infinity. Two already suffice for the denominator bound. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

/-- Dehomogenizing a binary cubic at [z:1] keeps degree three if the
point [1:0] is outside. A nonzero derivative at each root gives three
distinct points in that same chart. -/
theorem binaryCubic_simpleRoots {H : Poly k 2} (hom : H.IsHomogeneous 3)
    (outside : eval (Pi.single 0 1 : Vec k 2) H ≠ 0)
    (simple : ∀ z : k, eval ![z,1] H = 0 → eval ![z,1] (pderiv 0 H) ≠ 0) :
    ∃ S : Finset k, S.card = 3 ∧ ∀ z, z ∈ S ↔ eval ![z,1] H = 0 := by
  classical
  obtain ⟨P,upper,eq,_⟩ := binaryForm_univariate H hom
  have coeff : P.coeff 3 ≠ 0 := by
    rw [← eq] at outside
    simpa [Polynomial.homogenize,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,MvPolynomial.eval_monomial,Finsupp.prod_fintype,Fin.prod_univ_two,Pi.single_apply] using outside
  have pd := upper.antisymm (Polynomial.le_natDegree_of_ne_zero coeff)
  have nz : P ≠ 0 := by rintro rfl; simp at coeff
  have value (z : k) : P.eval z = eval ![z,1] H := by
    rw [← eq,Polynomial.eval_homogenize upper _ (by simp)]; simp
  let V : Fin 2 → Polynomial k := ![Polynomial.X,1]
  have chart (z : k) (f : Poly k 2) : (aeval V f).eval z = eval ![z,1] f := by
    change Polynomial.evalRingHom z (eval₂Hom Polynomial.C V f) = _
    rw [map_eval₂Hom,show (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id k by ext; simp]
    change eval (fun i ↦ (V i).eval z) f = _
    exact congrArg (fun x : Vec k 2 ↦ eval x f) (funext fun i ↦ by fin_cases i <;> simp [V])
  have chartEq : P = aeval V H := Polynomial.funext fun z ↦ (value z).trans (chart z H).symm
  have deriv (z : k) : P.derivative.eval z = eval ![z,1] (pderiv 0 H) := by
    rw [chartEq,derivative_aeval,Fin.sum_univ_two]
    simpa [V] using chart z (pderiv 0 H)
  have sep : P.Separable := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k P P.derivative).mpr
    intro z
    change P.eval z ≠ 0 ∨ P.derivative.eval z ≠ 0
    rw [value,deriv]
    exact or_iff_not_imp_left.mpr fun h ↦ simple z (not_not.mp h)
  refine ⟨P.roots.toFinset,?_,fun z ↦ ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots sep),← (IsAlgClosed.splits P).natDegree_eq_card_roots,pd]
  · rw [Multiset.mem_toFinset,Polynomial.mem_roots nz]
    exact (value z).congr_left

omit [IsAlgClosed k] [CharZero k] in
/-- The univariate chart gives distinct projective poles. -/
theorem binaryCubic_distinctPoles {H : Poly k 2} (hom : H.IsHomogeneous 3)
    {S : Finset k} (size : S.card = 3) (roots : ∀ z, z ∈ S ↔ eval ![z,1] H = 0) :
    (hypersurface H).Nontrivial := by
  obtain ⟨a,b,ha,hb,ab⟩ := Finset.one_lt_card_iff.mp (show 1 < S.card by omega)
  have ne (t : k) : (![t,1] : Vec k 2) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  let pt (t : k) := Projectivization.mk k ![t,1] (ne t)
  have on (t : k) (mem : t ∈ S) : pt t ∈ hypersurface H := by
    obtain ⟨s,rep⟩ := Projectivization.exists_smul_eq_mk_rep k ![t,1] (ne t)
    change eval (pt t).rep H = 0
    change (s:k) • ![t,1] = (pt t).rep at rep
    rw [← rep,hom.eval_smul,(roots t).mp mem,mul_zero]
  refine ⟨pt a,on a ha,pt b,on b hb,?_⟩
  intro h
  obtain ⟨s,eq⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).mp h
  have one : s = 1 := by simpa using congrFun eq 1
  exact ab (by simpa [one] using (congrFun eq 0).symm)

/-- The same bounded integer axis avoids the cubic centre and cuts out
three simple geometric poles. It applies to every plane parallel to it. -/
theorem cubicPencil_threePoles (G : Poly k 3) (hom : G.IsHomogeneous 3) (irr : Irreducible G) :
    ∃ (a : Fin 2 → Fin 4) (j : Fin 7), let w := fun i ↦ ((a i).val:k)
      let L := cubicPencilMap w (j.val:k)
      let H := linearPullback L G
      eval (cubicPencilCentre w) G ≠ 0 ∧
      (∀ x : Vec k 2, x ≠ 0 → eval (L x) G = 0 → eval (L x) (polar G (cubicPencilCentre w)) ≠ 0) ∧
      (∃ S : Finset k, S.card = 3 ∧ ∀ z, z ∈ S ↔ eval ![z,1] H = 0) ∧ (hypersurface H).Nontrivial := by
  obtain ⟨a,j,out,transverse⟩ := cubicPencil_transverseLine G hom irr
  let w (i) := ((a i).val:k)
  let L := cubicPencilMap w (j.val:k)
  let H := linearPullback L G
  let e : Vec k 2 := Pi.single 0 1
  have centre : L e = cubicPencilCentre w := by funext i; fin_cases i <;> simp [L,e,cubicPencilMap,cubicPencilCentre]
  have hh := homogeneous_linearPullback L hom
  have outside : eval e H ≠ 0 := by rw [show H = _ from rfl,eval_linearPullback,centre]; exact out
  have dH : pderiv 0 H = linearPullback L (polar G (cubicPencilCentre w)) := by
    have d := polar_linearPullback L G e
    simpa [e,polar,Fin.sum_univ_two,Pi.single_apply,centre,H] using d
  have simple (z : k) (hz : eval ![z,1] H = 0) : eval ![z,1] (pderiv 0 H) ≠ 0 := by
    rw [dH,eval_linearPullback]
    apply transverse
    · intro eq; exact one_ne_zero (congrFun eq 1)
    · exact (eval_linearPullback L _ G).symm.trans hz
  obtain ⟨S,size,roots⟩ := binaryCubic_simpleRoots hh outside simple
  exact ⟨a,j,out,transverse,⟨S,size,roots⟩,binaryCubic_distinctPoles hh size roots⟩

end DimensionGrowth
