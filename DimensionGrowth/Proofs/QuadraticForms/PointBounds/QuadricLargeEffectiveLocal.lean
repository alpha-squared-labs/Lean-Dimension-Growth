/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankLocal
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreEssential
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! Automatic high transverse rank for large effective dimension in a
residue-field adapted quadric model. -/

public noncomputable section
open MvPolynomial Module Matrix
open scoped Classical
namespace DimensionGrowth

/-- A transverse radical direction is detected by a homogeneous ternary
quadric. Tangential essentiality makes this map injective on the radical. -/
theorem quadricCentre_radical_le_six {k : Type} [Field k] {N : ℕ} (M : Mat k N) (B : Fin N → Poly k 3)
    (hom : ∀ i,(B i).IsHomogeneous 2) (essential : quadricZeroCentreTangentEssential M B) :
    finrank k M.mulVecLin.ker≤6 ∧ N≤M.rank+6 := by
  let W := homogeneousSubmodule (Fin 3) k 2
  let A := Fintype.linearCombination k B
  have into (x : Vec k N) : A x∈W := W.sum_mem fun i _ ↦ W.smul_mem (x i) (hom i)
  let J := (A.codRestrict W into).domRestrict M.mulVecLin.ker
  have inj : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro c hc
    apply Subtype.ext
    apply essential c c.property
    intro p
    have vanish : eval p (A c.val)=0 := congrArg (fun P : W ↦ eval p P.val) hc
    simpa only [A,Fintype.linearCombination_apply,map_sum,smul_eq_C_mul,map_mul,eval_C,map_zero,
      dot,quadricZeroCentreOutputs] using vanish
  have bound := LinearMap.finrank_le_finrank_of_injective (f:=J) inj
  have six : finrank k W=6 := by
    rw [show W=homogeneousSubmodule (Fin 3) k 2 from rfl,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,
      Fintype.card_fin,Nat.multichoose_eq]
    decide
  change finrank k M.mulVecLin.ker≤finrank k W at bound
  rw [six] at bound
  have dims := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun] at dims
  exact ⟨bound,by omega⟩

/-- For N≥19, equivalently at least 22 effective variables, the rank
threshold follows from effectiveness alone. All original displacements
and frequencies are covered on this rationally framed positive-output
family after any rational surjective pullback. -/
theorem quadricLargeEffective_localRows_pullback (N n : ℕ) (large : 19≤N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3<Fintype.card k →
      ∀ (G : Poly k (N+3)), G.IsHomogeneous 3 → effective G=N+3 →
      ∀ (M : Mat k N), M.IsSymm → ∀ (B : Fin N → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      let e := finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B)))
      0<e → (2≤e ∨ Claim.quadraticAndScalarSums) →
      ∀ (C : Vec k 3 → k), (∀ x t,eval (Fin.append x t) G=quadricZeroCentreModel M B C x t) →
      ∀ (L : Vec k n →ₗ[k] Vec k (N+3)), Function.Surjective L →
      let F := linearPullback L G
      let H := (coordinateHyperplane k ((0:Fin 3).natAdd N)).comap L
      let O := {x : Vec (Alg k) n | x ∉ baseSpace H}
      admissibleOpen (baseSpace H) O b ∧ ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → fitsFifth (fun z : Vec k (n+n) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) 33 b := by
  obtain ⟨b,high⟩ := quadricHighRank_localRows_pullback N n (by omega)
  refine ⟨b,?_⟩
  intro k _ _ _ card G cubic full M sym B hom e rank input C model
  have essential := quadricZeroCentre_tangentEssential_of_effective card G cubic full M sym B C model
  have nullity := (quadricCentre_radical_le_six M B hom essential).2
  exact high k card G cubic full M sym (by omega) B hom rank input C model

end DimensionGrowth
