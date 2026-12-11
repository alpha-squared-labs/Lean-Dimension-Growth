/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryScalarCodimension
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryOddRegularRows
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection

/-! Projection in the two original scalars on the regular-centre chart of the count for a large
ternary quadratic block. Width seven uses degrees four and five, width eight five and six. -/

public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
open Pencil

private theorem pairParameters_map {k : Type} [Field k] {m : ℕ} (F : Poly k (m+3))
    (h w : Vec k (m+3)) (a b : k) :
    let ι := algebraMap k (Alg k)
    largeTernary_pairParameters (geometric F) (extendVec ι h) (extendVec ι w) (ι a) (ι b)=
      extendVec ι (largeTernary_pairParameters F h w a b) := by
  intro ι
  have grad : gradientAt (geometric F) (extendVec ι h)=extendVec ι (gradientAt F h) := by
    funext j
    change eval (extendVec ι h) (pderiv j (map ι F))=ι (eval h (pderiv j F))
    rw [pderiv_map,MvPolynomial.map_eval]; rfl
  funext j
  cases j using Fin.addCases with
  | left j =>
    cases j using Fin.addCases with
    | left j => simp [largeTernary_pairParameters,grad,extendVec,front]
    | right j => fin_cases j <;> simp [largeTernary_pairParameters,extendVec,back]
  | right j => simp [largeTernary_pairParameters,grad,extendVec,back]

/-- The regular-centre part of the original nonopposite transform satisfies
the fifth-scale row budget for widths seven through nine. Constants precede the
finite field, cubic, frame and character. -/
theorem largeTernary_narrowRegularRows (m : ℕ) (hm : 7 ≤ m) (small : m ≤ 9)
    (regular : Claim.regularTernaryCentre referenceEtale := RegularTernaryCentre.referenceEtale_regularTernaryCentre)
    (projection : Claim.projectScalarStrata := projectScalarStrata) :
    ∃ C b p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
      p₀<ringChar k → ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ (F : Poly k (m+3)), F.IsHomogeneous 3 →
      ∀ (M : Mat k m), M.IsSymm → M.det≠0 → ∀ (B : Fin m → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      ∀ (c : Poly k 3), c.IsHomogeneous 3 →
      (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun z ↦ eval z c) x t) →
      let y := fun z : Vec k (m+3) ↦ back (m:=m) z 0
      fitsFifth (fun z ↦ scalarPiece ψ F {x | y x≠0} (largeTernaryRegularScalars y) (front z) (back z)) C b := by
  by_cases nine : m=9
  · obtain ⟨C,p,table⟩ := largeTernary_oddRegularRows m (by omega) (nine ▸ (by decide : Odd 9)) regular
    exact ⟨C,(m+3)+(m+3)+1,p,table⟩
  have narrow : m=7 ∨ m=8 := by omega
  let n := m+3
  let i := m-2
  let j := i-3
  let α := ((m:ℝ)+((i-1:ℕ):ℝ))/2
  let β := ((m:ℝ)+i)/2
  have choice : i=6 ∨ i=5 ∧ Odd m := by rcases narrow with rfl|rfl <;> decide
  have bud : 6*α≤5*(n:ℝ)-16 ∧ 6*β-j≤5*(n:ℝ)-16 ∧ β≤α+1 ∧ j≤3 := by
    rcases narrow with rfl|rfl <;> norm_num [α,β,n,j,i]
  obtain ⟨A,D,p,fixed⟩ := largeTernary_criticalPairBounds m i choice regular
  obtain ⟨e,support⟩ := largeTernary_scalarFibre_complexity m D
  obtain ⟨C,b,_,project⟩ := scalarPlaneAverage_fitsFifth projection n e j (by dsimp [i,n,j]; omega)
    α β A (Nat.cast_nonneg _) bud.1 bud.2.1
  refine ⟨⌈C⌉₊,b,p,?_⟩
  intro k _ _ _ _ hp ψ nt F hom M sym det B bh c ch form y
  let ι := algebraMap k (Alg k)
  obtain ⟨E,cx,cod,bound⟩ := fixed k hp ψ nt F hom M sym det B bh c ch form
  let S := largeTernary_scalarFibre (geometric F) E
  have cs := support (Alg k) (geometric F) ((hom.map ι).totalDegree_le) E cx
  have cuts (a : Vec (Alg k) 2) : codimAtLeast {z | a∈S z} j :=
    largeTernary_scalarFibre_codim bud.2.2.2 (geometric F) E cs cod a
  let T (z : Vec k (n+n)) (a : Vec k 2) : ℂ := phaseSum ψ
    {x | appendMask {v | y v≠0} (front (n:=n) z) x ∧ largeTernaryRegularScalars y (front z) x (a 0) (a 1)}
    (fun x ↦ a 0*eval x F+a 1*eval (x+front z) F+dot (back z) x)
  have avg (z : Vec k (n+n)) : scalarPlaneAverage (T z)=
      scalarPiece ψ F {v | y v≠0} (largeTernaryRegularScalars y) (front z) (back z) := by
    unfold scalarPiece scalarPlaneAverage
    rw [←(finTwoArrowEquiv k).symm.sum_comp,Fintype.sum_prod_type]
    rfl
  let q := residueSize k
  have qo : 1≤q := by change (1:ℝ) ≤ (Fintype.card k:ℝ); exact_mod_cast Fintype.card_pos (α:=k)
  have pair (z : Vec k (n+n)) (a : Vec k 2) (t : ℕ) (ht : i-1 ≤ t)
      (good : t < i → ¬geomGrid (S (extendVec ι z)) a) :
      ‖T z a‖ ≤ A*q^(((m:ℝ)+t)/2) := by
    let h := front (n:=n) z
    let w := back (m:=n) z
    by_cases live : a 0*a 1*(a 0+a 1)≠0
    · have nz := (mul_ne_zero_iff.mp live).2
      have bounds := bound h w (a 0) (a 1) nz t ht (fun low hit ↦ good low ⟨by
        change ι (a 0)+ι (a 1)≠0; rw [←map_add]; exact (map_ne_zero ι).mpr nz,by
        change largeTernary_pairParameters (geometric F) (extendVec ι h) (extendVec ι w) (ι (a 0)) (ι (a 1))∈E
        rw [pairParameters_map]
        exact hit⟩)
      have eq : {x | appendMask {v | y v≠0} h x ∧ largeTernaryRegularScalars y h x (a 0) (a 1)} =
          {x | appendMask {v | y v≠0} h x ∧ y (x+(a 1/(a 0+a 1)) • h)≠0} :=
        Set.ext fun _ ↦ and_congr_right fun _ ↦ and_iff_right live
      change ‖phaseSum ψ _ _‖ ≤ _
      rw [eq]
      exact bounds
    · have empty : {x | appendMask {v | y v≠0} h x ∧ largeTernaryRegularScalars y h x (a 0) (a 1)}=∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ live hx.2.1
      change ‖phaseSum ψ _ _‖ ≤ _
      rw [empty]
      simpa only [phaseSum,Set.mem_empty_iff_false,ite_false,sum_const_zero,norm_zero] using
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) A) (Real.rpow_nonneg (zero_le_one.trans qo) (((m:ℝ)+t)/2))
  have upper (z) (a) : ‖T z a‖ ≤ A*q^β := pair z a i (Nat.sub_le ..) (by simp)
  have mean (z) : ‖scalarPlaneAverage (T z)‖ ≤ A*q^β := by
    apply average_norm_le
    apply (sum_le_sum fun a _ ↦ upper z a).trans_eq
    simp [q,residueSize]
  have table := project k S T cs cuts mean (fun z a ↦ (upper z a).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le qo bud.2.2.1) (Nat.cast_nonneg A))) (fun z a off ↦
    pair z a (i-1) le_rfl (fun _ ↦ off))
  simp_rw [avg] at table
  exact table.monoConstant (Nat.le_ceil C)

end DimensionGrowth
