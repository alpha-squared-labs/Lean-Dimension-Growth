/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularNonzeroCentre
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularZeroCentre
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow

/-! The two complementary centre conditions in the binary nine-variable model
retain the same two original open endpoints. -/
public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical Pointwise
namespace DimensionGrowth.NineRegular

theorem binaryPhaseOfTernaryBlock {k : Type} [Field k] [NeZero (2:k)] {G : Poly k (6+3)}
    (M : Mat k 6) (B : Fin 6 → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2)
    (rank : 2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))))
    (binary : ∀ i (t : Vec k 3),eval t (B i)=eval ![0,t 1,t 2] (B i)) (c : Poly k 3)
    (model : ∀ x t,eval (Fin.append x t) G=quadricZeroCentreModel M B (fun z ↦ eval z c) x t) :
    ∃ P : Fin 6 → Poly k 2,(∀ i,(P i).IsHomogeneous 2) ∧ 2≤finrank k (Submodule.span k (Set.range P)) ∧
      ∀ x t,eval (Fin.append x t) G=t 0*quad M x+2*dot (fun i ↦ eval ![t 1,t 2] (P i)) x+eval t c := by
  let Q := quadricZeroCentreRestriction B
  let P := fun i ↦ (2:k)⁻¹ • Q i
  have nons := NeZero.ne (2:k)
  have ph (i) : (P i).IsHomogeneous 2 := by
    simpa only [P,Q,quadricZeroCentreRestriction,smul_eq_C_mul] using (homogeneous_linearPullback flagTailLift (bh i)).C_mul (2:k)⁻¹
  have spanP : Submodule.span k (Set.range P)=Submodule.span k (Set.range Q) := by
    simp only [P,Set.range_smul,Submodule.span_smul_eq_of_isUnit _ _ (isUnit_iff_ne_zero.mpr (inv_ne_zero nons))]
  have phase (x : Vec k 6) (t : Vec k 3) : eval (Fin.append x t) G=
      t 0*quad M x+2*dot (fun i ↦ eval ![t 1,t 2] (P i)) x+eval t c := by
    have tail : flagTailLift ![t 1,t 2]=![0,t 1,t 2] := by funext i;fin_cases i <;> rfl
    have vals : (fun i ↦ eval ![t 1,t 2] (P i))=(2:k)⁻¹ • quadricZeroCentreOutputs B t := by
      funext i
      simp only [P,Q,quadricZeroCentreRestriction,smul_eq_C_mul,map_mul,eval_C,eval_linearPullback,tail,
        quadricZeroCentreOutputs,Pi.smul_apply,smul_eq_mul,binary i t]
    rw [model,vals]
    change _=t 0*quad M x+2*((2:k)⁻¹ • quadricZeroCentreOutputs B t) ⬝ᵥ x+eval t c
    rw [smul_dotProduct,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ nons,one_mul]
    rfl
  exact ⟨P,ph,spanP.symm ▸ rank,phase⟩

/-- The full nonopposite contribution of the nine-variable quotient for
all original shifts and frequencies. The coefficient of the linear term
in the public presentation is twice the binary vector of the nine-variable fourth-moment argument. -/
theorem nonopposite_rows (moment : Claim.twoOutputMoment := twoOutputMoment)
    (projection : Claim.projectScalarStrata := projectScalarStrata) : ∃ (A b p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)],
    p₀<ringChar k → ∀ (G : Poly k (6+3)),G.IsHomogeneous 3 →
    ∀ M : Mat k 6,M.IsSymm → M.det≠0 → ∀ B : Fin 6 → Poly k 3,(∀ i,(B i).IsHomogeneous 2) →
    2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
    (∀ i (t : Vec k 3),eval t (B i)=eval ![0,t 1,t 2] (B i)) →
    ∀ c : Poly k 3,c.IsHomogeneous 3 →
    (∀ x t, eval (Fin.append x t) G=quadricZeroCentreModel M B (fun z ↦ eval z c) x t) →
    ∀ ψ : AddChar k ℂ,ψ≠1 → let y := fun z : Vec k 9 ↦ back (m:=6) (n:=3) z 0
    fitsFifth (n:=9) (fun z ↦ scalarPiece ψ G {x | y x≠0} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) A b := by
  obtain ⟨j,D,posD,zero⟩ := zeroCentre_rows
  obtain ⟨p,b,C,posC,regular⟩ := regularNonzeroCentre_rows moment projection
  obtain ⟨A,cap⟩ := exists_nat_ge (D+C)
  refine ⟨A,j+b,p,?_⟩
  intro k _ _ _ hp G gh M sym det B bh rank binary c ch model ψ nt y
  obtain ⟨P,ph,rankP,phase⟩ := binaryPhaseOfTernaryBlock M B bh rank binary c model
  have first := zero k G gh M sym det B bh rank (fun z ↦ eval z c) model ψ nt
  have second := regular k hp G gh M sym det P c ph ch rankP phase ψ nt
  apply fitsFifth.monoConstant _ cap
  have total := fitsFifth_add posD posC first second
  apply (congrArg (fun U : Vec k (9+9) → ℂ ↦ fitsFifth U (D+C) (j+b)) ?_).mpr total
  funext z
  let h := front (m:=9) (n:=9) z
  let w := back (m:=9) (n:=9) z
  change scalarPiece ψ G _ _ h w=scalarPiece ψ G _ (largeTernaryZeroScalars y) h w+
    scalarPiece ψ G _ (fun h x a r ↦ a*r*(a+r)≠0 ∧ y (x+(r/(a+r)) • h)≠0) h w
  have lin (x : Vec k 9) (r : k) : y (x+r • h)=y x+r*y h := rfl
  unfold scalarPiece
  rw [←mul_add,←Finset.sum_add_distrib]
  apply congrArg _
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  unfold phaseSum
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Set.mem_ofPred_eq,largeTernaryZeroScalars,lin]
  by_cases vanish : y x+r/(a+r)*y h=0 <;> simp [vanish] <;> rfl

end DimensionGrowth.NineRegular
