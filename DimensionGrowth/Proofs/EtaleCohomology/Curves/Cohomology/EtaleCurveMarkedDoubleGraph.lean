/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveMarkedDivisorEquality
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Divisors.EtaleCurveClassEqualityTest

/-! Rigidity and doubling of bounded reduced divisors are constructible
predicates on ordered points of the affine puncture. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections
open CurveMarkedPredicates
set_option quotPrecheck false
variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C]
  (f : C ⟶ Spec (.of k)) [IsProper f] [SmoothOfRelativeDimension 1 f]
  (dim : topologicalKrullDim C = 1) (o : closedPoints C)
local notation "Y" => {x : closedPoints C // x ≠ o}
local notation "p" => ordinaryClosedPrincipalDivisor C dim
local notation "q" => divisorParameterClass (p) o
variable {n : ℕ} (point : {x : closedPoints C // x ≠ o} → Vec k n) (inj : Function.Injective point)
  (chart : Cut (fun v : Vec k n ↦ v ∈ Set.range point))
  (principal : ∀ d, Test point (fun s : Fin d → {x : closedPoints C // x ≠ o} ↦
    divisorParameterClass (ordinaryClosedPrincipalDivisor C dim) o (∑ i, WeilDivisor.ofPoint (s i).val) = 0))

include f inj chart principal in
/-- The reduced representative condition is tested against all other
effective representatives up to the degree of this tuple. -/
theorem reducedMarkedDivisor_test (M : ℕ) (a : Fin (M+1)) :
    Test point (fun y : Fin a.val → Y ↦ CurveOrderedDivisor.divisor o M ⟨a,y⟩ ∈
      reducedDivisorParameters (p) o M) := by
  classical
  let test (d : Fin (a.val+1)) := Test.existsMarks chart
    ((parameterClassEquality_test f dim o point chart principal
      (Sum.inl : Fin a.val → Fin a.val ⊕ Fin d.val) Sum.inr).and
     (markedDivisor_equality_test o point inj
      (Sum.inl : Fin a.val → Fin a.val ⊕ Fin d.val) Sum.inr).not)
  apply (Test.some test).not.congr
  intro y
  let A := CurveOrderedDivisor.divisor o M ⟨a,y⟩
  have degree : WeilDivisor.degree A = a.val := CurveOrderedDivisor.divisor_degree o M ⟨a,y⟩
  have eff : 0 ≤ A := CurveOrderedDivisor.divisor_nonneg o M ⟨a,y⟩
  have away : A.coeff o = 0 := CurveOrderedDivisor.divisor_away o M ⟨a,y⟩
  change (¬ ∃ (d : Fin (a.val+1)) (z : Fin d.val → Y),
    (q) A = (q) (CurveOrderedDivisor.divisor o a.val ⟨d,z⟩) ∧
      A ≠ CurveOrderedDivisor.divisor o a.val ⟨d,z⟩) ↔ _
  change _ ↔ 0 ≤ A ∧ WeilDivisor.degree A ≤ M ∧ A.coeff o = 0 ∧ _
  rw [parameterClass_rigid_iff f dim o A away]
  constructor
  · intro no
    have bound : (a.val : ℤ) ≤ M := by exact_mod_cast (show a.val ≤ M by omega)
    refine ⟨eff,degree.trans_le bound,away,?_⟩
    intro B pos Bo size eq
    by_contra ne
    obtain ⟨⟨d,z⟩,hz⟩ := CurveOrderedDivisor.exists_tuple o a.val B pos Bo (size.trans_eq degree)
    exact no ⟨d,z,hz ▸ eq,hz ▸ ne⟩
  · rintro ⟨_,_,_,unique⟩ ⟨d,z,eq,ne⟩
    let t : CurveOrderedDivisor.Tuple o a.val := ⟨d,z⟩
    apply ne
    apply unique _ (CurveOrderedDivisor.divisor_nonneg o a.val t) (CurveOrderedDivisor.divisor_away o a.val t) _ eq
    rw [degree,CurveOrderedDivisor.divisor_degree]
    exact_mod_cast (show d.val ≤ a.val by omega)

include f inj chart principal in
/-- The doubled class relation on two prescribed degree strata, including
all repeated affine marks in either list. -/
theorem reducedMarkedDouble_test (M : ℕ) (a b : Fin (M+1)) :
    Test point (fun y : Fin a.val ⊕ Fin b.val → Y ↦
      let A := CurveOrderedDivisor.divisor o M ⟨a,y ∘ Sum.inl⟩
      let B := CurveOrderedDivisor.divisor o M ⟨b,y ∘ Sum.inr⟩
      A ∈ reducedDivisorParameters (p) o M ∧ B ∈ reducedDivisorParameters (p) o M ∧
      ∃ (u : Additive C.functionFieldˣ) (t : ℤ),
        A - 2 • B = (p) u + t • WeilDivisor.ofPoint o) := by
  let x : Fin a.val → Fin a.val ⊕ Fin b.val := Sum.inl
  let y : Fin (b.val+b.val) → Fin a.val ⊕ Fin b.val := Fin.append Sum.inr Sum.inr
  have cls := parameterClassEquality_test f dim o point chart principal x y
  apply ((reducedMarkedDivisor_test f dim o point inj chart principal M a).subst Sum.inl |>.and
    (((reducedMarkedDivisor_test f dim o point inj chart principal M b).subst Sum.inr).and cls)).congr
  intro s
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← divisorParameterClass_eq_double_iff]
  rw [Fin.sum_univ_add]
  simp only [y,Fin.append_left,Fin.append_right,← two_nsmul,map_nsmul]
  rfl

end DimensionGrowth.EtaleCompactSections
