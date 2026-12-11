/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralSignedCells
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPhaseGraph
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarKernelPairs
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! One integral family of inverse-coordinate cells for the whole joint
signed graph in the original parameters. Its size, equation degrees and
number of possible formats depend only on the original complexity. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.Fourier
open BettiPhaseGraph
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def jointSignedGraph {k : Type} [Field k] {p n : ℕ} (A : Phase k p n) : Set (Vec (Alg k) (p+n+2)) :=
  graph (joint A.domain) (fun x ↦ A.value (front x) (back x)) (fun x ↦ A.unit (front x) (back x))

def signedGraphFormatBudget (b : ℕ) : ℕ :=
  let c := 2*b+2
  c+c+c*c

/-- Both graph coordinates are adjoined on the joint (parameter,source)
space. The resulting budget is chosen before either arity and the field. -/
theorem boundedPhase_jointSignedGraph_complexity {k : Type} [Field k] {p n b : ℕ} (A : Phase k p n) (size : A.bounded b) :
    complexity (jointSignedGraph A) (signedGraphFormatBudget b) := by
  let c := 2*b+2
  let pick (j : Fin 2) : Fin ((p+n)+1) → Fin ((p+n)+2) :=
    Fin.append (Fin.castAdd 2) (fun _ ↦ j.natAdd (p+n))
  let read (v : Vec (Alg k) p → Vec (Alg k) n → Alg k) (y : Vec (Alg k) (p+n)) := v (front y) (back y)
  let mask (v) (j : Fin 2) := {y : Vec (Alg k) (p+n+2) | y ∘ pick j ∈ functionGraph (joint A.domain) (read v)}
  have test (v) (j : Fin 2) (y : Vec (Alg k) (p+n+2)) :
      y ∈ mask v j ↔ front y ∈ joint A.domain ∧ back y j = read v (front y) := by
    have stem : front (n:=1) (y ∘ pick j) = front y := funext (fun i ↦ congrArg y (Fin.append_left _ _ i))
    have last : (y ∘ pick j) (Fin.last (p+n)) = back y j := by
      change y (pick j ((0 : Fin 1).natAdd (p+n))) = _
      simp [pick,back,Fin.append_right]
    change (front (y ∘ pick j) ∈ joint A.domain ∧ _ = read v (front (y ∘ pick j))) ↔ _
    rw [stem,last]
  have eq : mask A.value 0 ∩ mask A.unit 1 = jointSignedGraph A := by
    ext y
    rw [Set.mem_inter_iff,test,test]
    constructor
    · rintro ⟨⟨hx,v⟩,_,u⟩
      exact ⟨hx,by funext j; fin_cases j <;> assumption⟩
    · rintro ⟨hx,coords⟩
      exact ⟨⟨hx,congrFun coords 0⟩,hx,congrFun coords 1⟩
  have dim := size.1.1
  have cap : p+n+2+b ≤ c := by dsimp [c]; omega
  exact eq ▸ ((size.2.1.pullCoordinates (pick 0)).enlarge cap).inter ((size.2.2.1.pullCoordinates (pick 1)).enlarge cap)

section Bounds
variable {b : ℕ} (s : IntegralPatternFormat b) (m : ℕ) (a : Finset (Fin s.1.val)) (j : Fin m)
local notation "R" => IntegralPatternRing m b s
local notation "J" => integralSignedCellIdeal s m a
local notation "T" => integralSignedCellRing s m a j

/-- The integral graph algebra defining each cell is finite type over the
integers, including localization at the sign coordinate and at two. -/
theorem integralSignedCell_finiteType : Algebra.FiniteType ℤ (integralSignedCellRing s m a j) := by
  have finite {P : Type} [CommRing P] [Algebra.FiniteType ℤ P] (I : Ideal (Poly P m)) (h : Poly P m) :
      Algebra.FiniteType ℤ (principalEquationRing I h) := by
    have fg : Algebra.FiniteType ℤ (Poly P m ⧸ I) := Algebra.FiniteType.trans (S:=P) inferInstance inferInstance
    exact Algebra.FiniteType.trans (S:=Poly P m ⧸ I) fg inferInstance
  exact finite (J) _

/-- The accepted cell count, equation count, degrees of the equations and
degree of the single denominator are bounded over the integers. -/
theorem integralSignedCell_bounds :
    s.2.card ≤ 2^(b*b) ∧ a.card ≤ b*b ∧
      (∀ i : Fin s.1.val,(integralPatternTest s m i).totalDegree ≤ b) ∧
        (integralSignedCellDenominator s m a j).totalDegree ≤ 1+b*b*b := by
  have num : s.1.val ≤ b*b := Nat.le_of_lt_succ s.1.isLt
  have row (i : Fin s.1.val) : (integralPatternTest s m i).totalDegree ≤ b := degree_affineFromCoefficients _
  have ar (v : Finset (Fin s.1.val)) : v.card ≤ b*b := (Finset.card_le_univ v).trans (by simpa using num)
  have cards : s.2.card ≤ 2^(b*b) :=
    (Finset.card_le_univ s.2).trans (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) num)
  refine ⟨cards,ar a,row,?_⟩
  have prod : (∏ i ∈ aᶜ,integralPatternTest s m i).totalDegree ≤ b*b*b := calc
    _ ≤ ∑ i ∈ aᶜ,(integralPatternTest s m i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ _i ∈ aᶜ,b := Finset.sum_le_sum (fun i _ ↦ row i)
    _ = aᶜ.card*b := by simp
    _ ≤ b*b*b := Nat.mul_le_mul_right _ (ar _)
  have first : ((2 : Poly (R) m)*X j).totalDegree ≤ 1 := (totalDegree_mul ..).trans (by
    rw [show (2 : Poly (R) m) = C (2 : R) from (map_ofNat _ 2).symm]
    simp)
  exact (totalDegree_mul ..).trans (Nat.add_le_add first prod)
end Bounds

/-- Every bounded signed phase in odd characteristic has a single integral
coefficient point for the full joint graph. Accepted cells partition its
geometric points uniquely; each retains the original parameter coordinates,
phase coordinate and invertible quadratic coordinate. -/
theorem boundedPhase_integralSignedGraphCells {k : Type} [Field k] {p n b : ℕ} (A : Phase k p n) (size : A.bounded b)
    (odd : ringChar k ≠ 2) :
    ∃ (s : IntegralPatternFormat (signedGraphFormatBudget b)) (φ : IntegralPatternRing (p+n+2) _ s →+* Alg k),
      ∀ y : Vec (Alg k) (p+n+2), y ∈ jointSignedGraph A ↔
        ∃! a : {a // a ∈ s.2}, y ∈ principalEquationPoints (integralSignedCellIdeal s (p+n+2) a.val)
          (integralSignedCellDenominator s (p+n+2) a.val ((1 : Fin 2).natAdd (p+n))) φ := by
  classical
  obtain ⟨s,φ,pres⟩ := complexity_eq_integralPatternFibre (boundedPhase_jointSignedGraph_complexity A size)
  refine ⟨s,φ,fun y ↦ ?_⟩
  let mask := Finset.univ.filter (fun i ↦ eval₂ φ y (integralPatternTest s (p+n+2) i)=0)
  have accepts : y ∈ jointSignedGraph A ↔ mask ∈ s.2 := by
    rw [pres]
    change Finset.univ.filter (fun i ↦ eval y (map φ (integralPatternTest s (p+n+2) i))=0) ∈ s.2 ↔ _
    simp only [mask,eval₂_eq_eval_map]
  let j := (1 : Fin 2).natAdd (p+n)
  have two : (2 : Alg k) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)
  constructor
  · intro hy
    have value : y j = A.unit (front (front y)) (back (front y)) := congrFun hy.2 (1 : Fin 2)
    have nz : y j ≠ 0 := by rw [value]; exact size.2.2.2.2.2 (front y) hy.1
    refine ⟨⟨mask,accepts.mp hy⟩,(integralSignedCell_points s _ _ j φ y).mpr ⟨two,nz,rfl⟩,?_⟩
    intro a ha
    exact Subtype.ext ((integralSignedCell_points s _ _ j φ y).mp ha).2.2.symm
  · rintro ⟨a,on,_⟩
    apply accepts.mpr
    rw [show mask = a.val from ((integralSignedCell_points s _ _ j φ y).mp on).2.2]
    exact a.property

end DimensionGrowth.Fourier
