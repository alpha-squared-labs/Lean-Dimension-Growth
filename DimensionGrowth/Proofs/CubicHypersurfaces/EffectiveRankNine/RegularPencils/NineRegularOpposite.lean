/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryOriginalShiftLocus
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryOppositeFiniteRows
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftHyperplanes

/-! Width six in the nine-variable fourth-moment argument: the unmasked opposite scalars and the
exceptional displacements of either deleted endpoint hyperplane. -/
public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth.NineRegular

private theorem forgetBinaryOpen {k : Type} [Field k] {n : ℕ} {F : Poly k n}
    (shape : ternaryBlock F 6 true) : ternaryBlock F 6 false := by
  obtain ⟨M,B,c,sym,det,hb,hc,rank,_,model⟩ := shape
  exact ⟨M,B,c,sym,det,hb,hc,rank,(fun h ↦ Bool.noConfusion h),model⟩

/-- The opposite scalar table and the geometric codimension-five bound
for any deleted endpoint hyperplane, in the same original coordinates,
also with arbitrary vertex. -/
theorem originalOpposite_rows (n : ℕ) (gauss : Claim.quadraticAndScalarSums := quadraticAndScalarSums_proved) : ∃ b : ℕ,∀ (k : Type) [Field k] [Fintype k]
    (F : Poly k n),3<ringChar k → geoForm 3 F → effective F=9 → ternaryBlock F 6 true →
    (∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k (n+n) ↦ if front z∈vertex F then 0 else
      scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) 2 b) ∧
    codimAtLeast {h | (hessian (geometric F) h).rank≤2} 5 ∧
    ∀ J : Submodule (Alg k) (Vec (Alg k) n),finrank (Alg k) J+1=n →
      codimAtLeast {h | ∀ x∈J,eval (x+h) (geometric F)=eval x (geometric F)} 5 := by
  obtain ⟨b,opp⟩ := largeTernary_opposite_original_fitsFifth_of_six 6 n le_rfl gauss
  refine ⟨b,?_⟩
  intro k _ _ F char geo eff shape
  have form := forgetBinaryOpen shape
  have low := largeTernary_originalLowHessian_of_six (m:=6) le_rfl char geo eff form
  refine ⟨fun ψ nt ↦ opp k F ψ char geo nt eff form,low,?_⟩
  intro J rank
  let η := algebraMap k (Alg k)
  have nz (i : ℕ) (pos : 0 < i) (hi : i≤3) : (i:k)≠0 := fun van ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd pos ((ringChar.spec k i).mp van))
  let : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero η).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero η).mpr (NeZero.ne (3:k))⟩
  have sub : {h | ∀ x∈J,eval (x+h) (geometric F)=eval x (geometric F)}⊆
      {h | (hessian (geometric F) h).rank≤2} :=
    fun h hh ↦ cubicHyperplaneTranslation_rank (geo.1.map η) J rank h hh
  rcases low with empty|⟨le,d⟩
  · exact Or.inl (Set.subset_empty_iff.mp (empty ▸ sub))
  · exact Or.inr ⟨le,(affineDim_mono sub).trans d⟩

end DimensionGrowth.NineRegular
