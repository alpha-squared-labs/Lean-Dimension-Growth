/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.MarkedPencilSubstitution
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.GenericHyperplaneIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.Basic

/-! The incidence equation of hyperplanes through the origin. A slope is
eliminated on the open where its point coordinate is nonzero. With at
least two point coordinates there is no factor on the complementary
divisor. The result applies to a pencil translated to any marked point. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

private theorem coordinateHyperplaneWitness [IsAlgClosed k] {F : Poly k n} (irr : Irreducible F) (degree : 2 ≤ F.totalDegree)
    {i j : Fin n} (neq : i≠j) : ∃ p : Vec k n,p i=0 ∧ p j≠0 ∧ eval p F≠0 := by
  classical
  let I := Ideal.span ({X i} : Set (Poly k n))
  have ip : I.IsPrime := (Ideal.span_singleton_prime (X_ne_zero i)).mpr (prime_X (i:=i))
  have nd : X j ∉ I := fun h ↦ neq (X_dvd_X.mp (Ideal.mem_span_singleton.mp h))
  by_contra! van
  have incl := vanishingIdeal_le_prime_of_open I ip (X j) nd {p | eval p F=0} (by
    intro p hp nz
    have hx := hp (X i) (Ideal.mem_span_singleton_self _)
    exact van p (by simpa using hx) (by simpa using nz))
  have dvd : X i ∣ F := Ideal.mem_span_singleton.mp (incl (show F ∈ vanishingIdeal k {p : Vec k n|eval p F=0} from
    fun _ h ↦ h))
  have low := totalDegree_le_of_dvd_of_isDomain ((prime_X (i:=i)).irreducible.associated_of_dvd irr dvd).symm.dvd (X_ne_zero i)
  simp only [totalDegree_X] at low
  omega

private abbrev MarkedSlopes (k : Type) [Field k] (r : ℕ) := Poly k r
private abbrev MarkedCoefficients (k : Type) [Field k] (r : ℕ) := Poly (MarkedSlopes k r) (r+1)

private def tailProduct (k : Type) [Field k] (r : ℕ) : MarkedCoefficients k r :=
  ∑ j : Fin r, C (X j) * X j.succ

private def reordered (F : Poly k ((n+1)+1)) : Polynomial (MarkedCoefficients k n) :=
  finSuccEquiv (MarkedSlopes k n) (n+1) (map C F)

private theorem reordered_irreducible {F : Poly k ((n+1)+1)} (irr : Irreducible F) : Irreducible (reordered F) := by
  let u := commAlgEquiv k (Fin n) (Fin ((n+1)+1))
  have pri : Prime (map (C : k →+* MarkedSlopes k n) F) := by
    rw [←commAlgEquiv_C]
    exact (MulEquiv.prime_iff u.toMulEquiv).mpr ((MvPolynomial.prime_C_iff _).mpr irr.prime)
  exact (MulEquiv.irreducible_iff (finSuccEquiv (MarkedSlopes k n) (n+1)).toMulEquiv).mpr pri.irreducible

private theorem reordered_eval (F : Poly k ((n+1)+1)) (y : Vec k (n+1)) (w : Vec k n) :
    eval₂Hom (eval w) y ((reordered F).eval (tailProduct k n)) =
      eval (Fin.cons (∑ j : Fin n,w j*y j.succ) y) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [reordered,finSuccEquiv_apply]
  | add a b ha hb => simpa only [map_add,reordered,Polynomial.eval_add] using congrArg₂ (·+·) ha hb
  | mul_X a j ha =>
    simp only [reordered,map_mul,map_X,Polynomial.eval_mul]
    rw [←show eval₂Hom (eval w) y ((reordered a).eval (tailProduct k n)) =
      eval (Fin.cons (∑ j : Fin n,w j*y j.succ) y) a from ha]
    congr 1
    cases j using Fin.cases with
    | zero => simp [finSuccEquiv_X_zero,tailProduct]
    | succ j => simp [finSuccEquiv_X_succ]

private theorem markedBoundary_notDvd [IsAlgClosed k] {F : Poly k (((n+1)+1)+1)} (irr : Irreducible F) (degree : 2 ≤ F.totalDegree) :
    ¬(X 0 : MarkedCoefficients k (n+1)) ∣ (reordered F).eval (tailProduct k (n+1)) := by
  let a : Fin (((n+1)+1)+1) := (0 : Fin ((n+1)+1)).succ
  let b : Fin (((n+1)+1)+1) := (0 : Fin (n+1)).succ.succ
  have ne : a≠b := fun e ↦ by
    have x := congrArg Fin.val e
    change (0+1 : ℕ) = (0+1)+1 at x
    omega
  obtain ⟨p,hp,nq,nf⟩ := coordinateHyperplaneWitness irr degree ne
  let y := Fin.tail p
  let w : Vec k (n+1) := Pi.single 0 (p 0 / p b)
  have prod : ∑ j : Fin (n+1),w j*y j.succ = p 0 := by
    simp only [w,Pi.single_apply,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact div_mul_cancel₀ _ nq
  rintro ⟨Q,h⟩
  have v := congrArg (eval₂Hom (eval w) y) h
  rw [reordered_eval,prod,show Fin.cons (p 0) y=p from Fin.cons_self_tail p,map_mul,eval₂Hom_X'] at v
  exact nf (v.trans (by rw [show y 0=0 from hp,zero_mul]))

/-- The universal equation of hyperplanes passing through the origin,
with a common set of slope variables in the coefficient ring. -/
def markedHyperplanePolynomial (F : Poly k (n+1)) : Poly (Poly k n) n := parallelHyperplaneSlice X 0 (map C F)

private def markedOrder (k : Type) [Field k] (r : ℕ) :
    Poly (Poly k (r+1)) (r+1) ≃+* Polynomial (MarkedCoefficients k r) :=
  ((commAlgEquiv k (Fin (r+1)) (Fin (r+1))).toRingEquiv.trans (finSuccEquiv (Poly k (r+1)) r).toRingEquiv).trans
    (Polynomial.mapEquiv (commAlgEquiv k (Fin r) (Fin (r+1))).toRingEquiv)

private theorem markedOrder_form (F : Poly k ((n+1)+1)) : markedOrder k n (markedHyperplanePolynomial F) =
    (reordered F).comp (Polynomial.C (X 0)*Polynomial.X+Polynomial.C (tailProduct k n)) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [markedOrder,markedHyperplanePolynomial,parallelHyperplaneSlice,reordered,finSuccEquiv_apply]
  | add f g hf hg =>
    simpa only [map_add,markedHyperplanePolynomial,parallelHyperplaneSlice,reordered,Polynomial.add_comp] using congrArg₂ (·+·) hf hg
  | mul_X f i hf =>
    have mul (A B : Poly k ((n+1)+1)) : markedHyperplanePolynomial (A*B)=markedHyperplanePolynomial A*markedHyperplanePolynomial B := by
      simp [markedHyperplanePolynomial,parallelHyperplaneSlice]
    rw [mul,map_mul,hf]
    have prod (A B : Poly k ((n+1)+1)) : reordered (A*B)=reordered A*reordered B := by simp [reordered]
    rw [prod,Polynomial.mul_comp]
    congr 1
    cases i using Fin.cases with
    | zero =>
      simp [markedHyperplanePolynomial,parallelHyperplaneSlice,markedOrder,reordered,finSuccEquiv_apply,
        Fin.sum_univ_succ,tailProduct,Polynomial.map_sum]
    | succ i =>
      simp [markedHyperplanePolynomial,parallelHyperplaneSlice,markedOrder,reordered,finSuccEquiv_apply]

/-- Over an algebraically closed field the total equation of hyperplanes
through a fixed origin is already irreducible when the ambient space
has at least three coordinates and the original degree is at least two. -/
theorem markedHyperplanePolynomial_irreducible [IsAlgClosed k] {F : Poly k (((n+1)+1)+1)}
    (irr : Irreducible F) (degree : 2 ≤ F.totalDegree) : Irreducible (markedHyperplanePolynomial F) := by
  apply (MulEquiv.irreducible_iff (markedOrder k (n+1)).toMulEquiv).mp
  change Irreducible (markedOrder k (n+1) (markedHyperplanePolynomial F))
  rw [markedOrder_form]
  exact irreducible_comp_primeSlope _ (reordered_irreducible irr) _ _ (prime_X (i:=0)) (markedBoundary_notDvd irr degree)

end DimensionGrowth
