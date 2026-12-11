/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquarePresentation
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryCentreProjective
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryNonoppositeRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryBasePointCoordinates
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernarySquareModel

/-! A rank-one centre over a number field is reduced to a single
explicit finite field sum on its nonzero residual cube. All zero-cube
frames already have the required rows in the original eight variables. -/

public noncomputable section
open MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

@[expose] def ternarySquareFrame {k : Type} [Field k] (κ : k) (F : Poly k 8) : Prop :=
  ∃ e : Vec k 8 ≃ₗ[k] (Vec k 5 × Vec k 3), ∀ a x,
    eval (e.symm (a,x)) F=dot a (ternarySquareCentreMap x)+κ*(x 2)^3

/-- The absolute constants and the characteristic threshold precede
the residue field, the nonzero residual coefficient and the character. -/
@[expose] def UniformSquareCentreRuledSums : Prop :=
  ∃ (p : ℕ) (A : ℝ), ∀ (k : Type) [Field k] [Fintype k], max 3 p<ringChar k →
    ∀ κ : k, κ≠0 → SquareCentreRuledSumBound k κ A

/-- A single fixed rational surface, with its three variable Fourier
frequencies, suffices over every residue field of large characteristic. -/
@[expose] def UniformFixedSquareSurfaceBound : Prop :=
  ∃ (p : ℕ) (A : ℝ),∀ (k : Type) [Field k] [Fintype k], max 3 p<ringChar k →
    FixedSquareSurfaceBound k A

private def squareForms {k : Type} [Field k] (κ : k) : NormalForms k 3 5 :=
  { ternarySquareCentreNormalForms k with
    residual := C κ*X (2:Fin 3)^3
    cubic := by simpa using (((isHomogeneous_X k (2:Fin 3)).pow 3).C_mul κ) }

private theorem squareForms_baseChange {k : Type} [Field k] (κ : k) (i : Fin 5) :
    (squareForms (algebraMap k (Alg k) κ)).outputs i=geometric ((squareForms κ).outputs i) := by
  fin_cases i <;> simp [squareForms,ternarySquareCentreNormalForms,squareNormalForms,omitLastSquare,sixTernarySquare,geometric]

theorem fiveTernary_squareFrame_deletedRows_onOpen (A : ℝ) : ∃ (b : ℕ) (C : ℝ), 0<C ∧
    ∀ (k : Type) [Field k] [Fintype k] (F : Poly k 8) (κ : k), 3<ringChar k →
      ternarySquareFrame κ F → (κ≠0 → SquareCentreOpenSumBound k κ A) →
      ∃ Z : Set (Vec (Alg k) 8), complexity Z 17 ∧ codimAtLeast Z 2 ∧ ∀ ψ : AddChar k ℂ,ψ≠1 →
        rows (fun u : Vec k (8+8) ↦ if front u=0 then 0 else
          scalarPiece ψ F {x|¬geomGrid Z x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front u) (back u))
          fiveTernaryNonoppositeTable b C := by
  obtain ⟨C,b,cp,table⟩ := fiveTernary_squareCentre_traceRows_onOpen A
  refine ⟨16+b,C,cp,?_⟩
  rintro k _ _ F κ large ⟨e,form⟩ bound
  let : NeZero (2:k) := ⟨Ring.two_ne_zero (by omega)⟩
  let φ := algebraMap k (Alg k)
  let H := squareForms κ
  let M := squareForms (φ κ)
  have residual (x : Vec k 3) : eval x H.residual=κ*(x 2)^3 := by simp [H,squareForms]
  have orig (x : Vec k 3) : H.mapValue x=ternarySquareCentreMap x := ternarySquareCentreNormalForms_value x
  have geom (x : Vec (Alg k) 3) : M.mapValue x=ternarySquareCentreMap x := ternarySquareCentreNormalForms_value x
  have defn := squareForms_baseChange κ
  apply fiveTernary_deletedRows_of_frameTrace F e H M defn (fun a x ↦ by rw [orig,residual];exact form a x)
  intro ψ nt
  exact table k κ H M defn orig geom residual bound ψ nt (ne_of_gt large)

theorem fiveTernary_squareFrame_deletedRows (A : ℝ) : ∃ (b : ℕ) (C : ℝ), 0<C ∧
    ∀ (k : Type) [Field k] [Fintype k] (F : Poly k 8) (κ : k), 3<ringChar k →
      ternarySquareFrame κ F → (κ≠0 → SquareCentreRuledSumBound k κ A) →
      ∃ Z : Set (Vec (Alg k) 8), complexity Z 17 ∧ codimAtLeast Z 2 ∧ ∀ ψ : AddChar k ℂ,ψ≠1 →
        rows (fun u : Vec k (8+8) ↦ if front u=0 then 0 else
          scalarPiece ψ F {x|¬geomGrid Z x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front u) (back u))
          fiveTernaryNonoppositeTable b C := by
  obtain ⟨b,C,cp,rows⟩ := fiveTernary_squareFrame_deletedRows_onOpen A
  exact ⟨b,C,cp,fun k _ _ G κ large frame bound ↦ rows k G κ large frame (fun nk ↦ (bound nk).onOpen)⟩

/-- The full masked four-row estimate for the zero-cube square centre,
including every displacement and every twisting frequency. -/
theorem fiveTernary_squareZero_deletedRows :
    EightModelRowsOn (fun _ _ G ↦ ternarySquareFrame 0 G) fiveTernaryNonoppositeTable := by
  obtain ⟨b,C,cp,rows⟩ := fiveTernary_squareFrame_deletedRows 0
  exact ⟨0,17,b,C,cp.le,fun k _ _ G large _ frame ↦ rows k G 0 large frame (fun h ↦ (h rfl).elim)⟩

/-- Every geometric rank-one centre, including all of its rational
forms, satisfies the original four rows under the one sum estimate. -/
theorem fiveTernary_rankOne_rows_of_ruledSums (estimate : UniformSquareCentreRuledSums) :
    EightModelRowsOn (fun _ _ G ↦ geomNormal G 3 5 (ternaryProjectionRank 1)) fiveTernaryNonoppositeTable := by
  obtain ⟨p,A,bound⟩ := estimate
  obtain ⟨b,C,cp,rows⟩ := fiveTernary_squareFrame_deletedRows A
  refine ⟨p,17,b,C,cp.le,?_⟩
  intro k _ _ G large hom geom
  have char : 3<ringChar k := lt_of_le_of_lt (le_max_left ..) large
  let : NeZero (2:k) := ⟨Ring.two_ne_zero (by omega)⟩
  let : NeZero (3:k) := ⟨fun zero ↦ char.not_ge
    (Nat.le_of_dvd (by decide) ((ringChar.spec k 3).mp (by simpa using zero)))⟩
  obtain ⟨e,κ,form⟩ := fiveTernary_rankOne_polynomialFrame G hom geom
  exact rows k G κ char ⟨e,form⟩ (bound k large κ)

theorem fiveTernary_rankOne_projective_of_ruledSums (estimate : UniformSquareCentreRuledSums)
    (good : Claim.goodReduction) (budget : Claim.arithmeticDisplacementBudget) (diff : Claim.twoPrimeDifference)
    (K : Type) [Field K] [NumberField K] (n : ℕ) : sharp K n (fun F _ ↦ geomNormal F 3 5 (ternaryProjectionRank 1)) :=
  fiveTernary_projective_of_rankRows 1 (by decide) fiveTernaryNonopposite_quarter
    (fiveTernary_rankOne_rows_of_ruledSums estimate) good budget diff K n

/-- The quartic branch is absorbed by the codimension-four row. The
remaining surface has fixed coefficients after rational changes of variables. -/
theorem fiveTernary_rankOne_rows_of_fixedSurface (estimate : UniformFixedSquareSurfaceBound) :
    EightModelRowsOn (fun _ _ G ↦ geomNormal G 3 5 (ternaryProjectionRank 1)) fiveTernaryNonoppositeTable := by
  obtain ⟨p,A,bound⟩ := estimate
  obtain ⟨b,C,cp,rows⟩ := fiveTernary_squareFrame_deletedRows_onOpen A
  refine ⟨p,17,b,C,cp.le,?_⟩
  intro k _ _ G large hom geom
  have char : 3<ringChar k := lt_of_le_of_lt (le_max_left ..) large
  let : NeZero (2:k) := ⟨Ring.two_ne_zero (by omega)⟩
  let : NeZero (3:k) := ⟨fun zero ↦ char.not_ge
    (Nat.le_of_dvd (by decide) ((ringChar.spec k 3).mp (by simpa using zero)))⟩
  obtain ⟨e,κ,form⟩ := fiveTernary_rankOne_polynomialFrame G hom geom
  exact rows k G κ char ⟨e,form⟩ fun nk a μ δ m d e nm nd ψ nt ↦
    fiveTernary_squareCentre_of_fixedSurface (bound k large) a μ δ κ m d e nm nd nk ψ nt

theorem fiveTernary_rankOne_projective_of_fixedSurface (estimate : UniformFixedSquareSurfaceBound)
    (good : Claim.goodReduction) (budget : Claim.arithmeticDisplacementBudget) (diff : Claim.twoPrimeDifference)
    (K : Type) [Field K] [NumberField K] (n : ℕ) : sharp K n (fun F _ ↦ geomNormal F 3 5 (ternaryProjectionRank 1)) :=
  fiveTernary_projective_of_rankRows 1 (by decide) fiveTernaryNonopposite_quarter
    (fiveTernary_rankOne_rows_of_fixedSurface estimate) good budget diff K n

end DimensionGrowth
