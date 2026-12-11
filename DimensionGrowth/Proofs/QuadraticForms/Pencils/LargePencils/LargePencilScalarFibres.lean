/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilRegularCentre
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FiniteRowSupports

/-! Project exceptional scalar pairs in the count for large regular binary pencils to the original shift and
frequency. A fibre of dimension at most one costs at most one scalar sum. -/
@[expose] public noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace DimensionGrowth.Pencil
open ZeroCentre (regularMember)

def scalarPlaneAverage {k : Type} [Field k] [Fintype k] (T : Vec k 2 → ℂ) : ℂ :=
  (Fintype.card k : ℂ)⁻¹^2 * ∑ a, T a

/-- The summand in the original two-endpoint transform after fixing both scalars. -/
def regularPairTerm {k : Type} [Field k] [Fintype k] {m : ℕ} (ψ : AddChar k ℂ)
    (F : Poly k (m+2)) (P : Pencil k m) (h w : Vec k (m+2)) (a : Vec k 2) : ℂ :=
  let S := {x | regularMember P (back (m:=m) (n:=2) x)}
  if a 0*a 1*(a 0+a 1)≠0 then
    phaseSum ψ {x | appendMask S h x ∧ regularMember P (back (x+(a 1/(a 0+a 1)) • h))}
      (fun x ↦ a 0*eval x F+a 1*eval (x+h) F+dot w x)
  else 0

theorem regularCentre_eq_average {k : Type} [Field k] [Fintype k] {m : ℕ}
    (ψ : AddChar k ℂ) (F : Poly k (m+2)) (P : Pencil k m) (h w : Vec k (m+2)) :
    regularCentrePiece ψ F P h w=scalarPlaneAverage (regularPairTerm ψ F P h w) := by
  unfold regularCentrePiece scalarPiece scalarPlaneAverage
  rw [←(finTwoArrowEquiv k).symm.sum_comp, Fintype.sum_prod_type]
  apply congrArg (_*·)
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  by_cases ok : a*b*(a+b)≠0 <;> simp [regularPairTerm,finTwoArrowEquiv,ok,phaseSum]

private theorem average_norm_le {k : Type} [Field k] [Fintype k] (T : Vec k 2 → ℂ)
    (Y : ℝ) (h : ∑ a,‖T a‖ ≤ residueSize k^2*Y) : ‖scalarPlaneAverage T‖ ≤ Y := by
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  rw [scalarPlaneAverage,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  change q⁻¹^2 * ‖∑ a,T a‖ ≤ Y
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans h) (sq_nonneg _)).trans_eq
    (by change q⁻¹^2*(q^2*Y)=Y; field_simp)

/-- A half-power jump in a two-scalar sum is charged only on bases where
the exceptional scalar fibre has full dimension. The row complexity and
amplitude precede every choice of residue field. -/
theorem scalarPlaneAverage_fitsFifth (projection : Claim.projectScalarStrata)
    (n b j : ℕ) (cap : j≤n+n) (α β A : ℝ) (ap : 0≤A)
    (budget₀ : 6*α≤5*(n:ℝ)-16) (budget₁ : 6*β-j≤5*(n:ℝ)-16) :
    ∃ (C : ℝ) (d : ℕ), 0≤C ∧ ∀ (k : Type) [Field k] [Fintype k]
      (S : Vec (Alg k) (n+n) → Set (Vec (Alg k) 2)) (T : Vec k (n+n) → Vec k 2 → ℂ),
      complexity (joint S) b → (∀ a,codimAtLeast {z | a∈S z} j) →
      (∀ z, ‖scalarPlaneAverage (T z)‖ ≤ A*residueSize k^β) →
      (∀ z a, ‖T z a‖ ≤ A*residueSize k^(α+1)) →
      (∀ z a, ¬geomGrid (S (extendVec (algebraMap k (Alg k)) z)) a → ‖T z a‖ ≤ A*residueSize k^α) →
      fitsFifth (fun z ↦ scalarPlaneAverage (T z)) C d := by
  obtain ⟨N,d,strata⟩ := projection (n+n) b
  let B := max 0 N
  let C := A*(1+B)
  have nb : 0≤B := le_max_left ..
  have ac : A≤C := le_mul_of_one_le_right ap (by linarith)
  let e := max (n+n+1) d
  refine ⟨C,(n+n)+Fintype.card Bool*((n+n)+e)+Fintype.card Bool,ap.trans ac,?_⟩
  intro k _ _ S T small slices total upper lower
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have qo : 1≤q := by
    change (1:ℝ) ≤ (Fintype.card k:ℝ)
    exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  let Z := {z | (S z).Nonempty ∧ affineDim (S z)=(2:ℕ)}
  obtain ⟨cx,cod,_⟩ := strata k S 2 j small le_rfl slices
  let set (i : Bool) : Set (Vec (Alg k) (n+n)) := if i then Z else Set.univ
  let weight (i : Bool) : ℝ × ℕ := if i then (β,j) else (α,0)
  apply fitsFifth_of_finiteSupports (b:=e) weight set
  · intro i; cases i <;> simp [weight,budget₀,budget₁]
  · intro i; cases i <;> simp [weight,cap]
  · intro i; cases i
    · let U : Chart (Alg k) (n+n) := ⟨[],[]⟩
      have whole : complexity (Set.univ : Set (Vec (Alg k) (n+n))) (n+n+1) :=
        ⟨by omega,[U],by simp,by simp [U,Chart.bounded],by simp [U,Chart.carrier]⟩
      exact whole.enlarge (le_max_left ..)
    · exact cx.enlarge (le_max_right ..)
  · intro i; cases i
    · exact Or.inr ⟨Nat.zero_le _,by simp [set,weight,affineDim_univ]⟩
    · simpa only [set,Z,weight,ite_true,Nat.sub_self,Nat.sub_zero] using cod
  intro z
  let y := extendVec (algebraMap k (Alg k)) z
  by_cases full : y∈Z
  · exact ⟨true,full,(total z).trans (mul_le_mul_of_nonneg_right ac (Real.rpow_nonneg qp.le β))⟩
  refine ⟨false,Set.mem_univ _,average_norm_le _ _ ?_⟩
  let X := univ.filter (geomGrid (S y) : Vec k 2 → Prop)
  have count : (X.card:ℝ)≤B*q := by
    rcases (S y).eq_empty_or_nonempty with empty|inhabited
    · have none : X=∅ := by ext a; simp [X,geomGrid,empty]
      rw [none,card_empty,Nat.cast_zero]; exact mul_nonneg nb qp.le
    have dim := dimAtMost_of_affineDim_le (S y) ((affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ 2))
    rcases dim with none|⟨t,ht,le⟩
    · exact (inhabited.ne_empty none).elim
    have top : t≤2 := by exact_mod_cast le
    have one : t≤1 := by
      by_contra! bad
      obtain rfl : t=2 := by omega
      exact full ⟨inhabited,ht⟩
    have points := (strata k S t j small top slices).2.2 y ⟨inhabited,ht⟩
    have same : (X : Set (Vec k 2))={a | geomGrid (S y) a} := by ext a; simp [X]
    have cnt := points.2
    rw [←same,Set.ncard_coe_finset] at cnt
    exact cnt.trans (mul_le_mul (le_max_right ..) ((pow_le_pow_right₀ qo one).trans_eq (pow_one _))
      (pow_nonneg qp.le _) nb)
  have term (a : Vec k 2) : ‖T z a‖ ≤ A*q^α + (if a∈X then A*q^(α+1) else 0) := by
    by_cases yes : a∈X
    · simp only [yes,ite_true]; exact (upper z a).trans (le_add_of_nonneg_left (mul_nonneg ap (Real.rpow_nonneg qp.le _)))
    · simp only [yes,ite_false,add_zero]; exact lower z a (fun h ↦ yes (mem_filter.mpr ⟨mem_univ _,h⟩))
  calc
    _ ≤ ∑ a, (A*q^α + (if a∈X then A*q^(α+1) else 0)) := sum_le_sum fun a _ ↦ term a
    _ = q^2*(A*q^α)+X.card*(A*q^(α+1)) := by simp [sum_add_distrib,q,residueSize]
    _ ≤ q^2*(A*q^α)+(B*q)*(A*q^(α+1)) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right count (mul_nonneg ap (Real.rpow_nonneg qp.le _)))
    _ = _ := by change _=q^2*(C*q^α); rw [Real.rpow_add_one qp.ne']; dsimp only [C]; ring

end DimensionGrowth.Pencil
