/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricScalarSweepAssembly
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryNarrowRegularRows
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient

/-! At full transverse rank the original regular centre of `Claim.quadricLocalRows` is the one in
`Claim.regularTernaryCentre`. Its proof allows every binary restriction. The
`Claim.quadricLocalRows` zero-centre table includes rank-one binary restrictions through GAUSS. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem quadricRegularCentre_eq_largeTernary {k : Type} [Field k] [Fintype k] {N : ℕ}
    (F : Poly k (N+3)) (ψ : AddChar k ℂ) (h w : Vec k (N+3)) :
    quadricRegularCentreScalarPiece F {t : Vec k 3 | t 0≠0} ψ (front h) (front w) (back h) (back w)=
      scalarPiece ψ F {y | (back (m:=N) y : Vec k 3) 0≠0}
        (largeTernaryRegularScalars (fun y : Vec k (N+3) ↦ (back (m:=N) y : Vec k 3) 0)) h w := by
  unfold quadricRegularCentreScalarPiece scalarPiece
  rw [show Fin.append (front (m:=N) h) (back (m:=N) h)=h from Fin.append_castAdd_natAdd,
      show Fin.append (front (m:=N) w) (back (m:=N) w)=w from Fin.append_castAdd_natAdd]
  apply congrArg _
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  apply congrArg (fun D ↦ phaseSum ψ D _)
  ext x
  change _ ∧ b*r*(b+r)≠0 ∧ quadricCentreCoefficient (back x) (back h) b r≠0 ↔
    _ ∧ b*r*(b+r)≠0 ∧ (back (m:=N) (x+(r/(b+r)) • h) : Vec k 3) 0≠0
  apply and_congr_right fun _ ↦ and_congr_right fun live ↦ ?_
  exact not_congr (quadricCentre_coefficient_zero_iff (back x) (back h) b r (right_ne_zero_of_mul live))

theorem quadricModel_residualPolynomial {k : Type} [Field k] {N : ℕ} (F : Poly k (N+3))
    (hom : F.IsHomogeneous 3) (M : Mat k N) (B : Fin N → Poly k 3) (C : Vec k 3 → k)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) :
    ∃ c : Poly k 3,c.IsHomogeneous 3 ∧ ∀ t,eval t c=C t := by
  let inclusion := (splitEndpointCoordinates k N 3).symm.toLinearMap.comp (LinearMap.inr k (Vec k N) (Vec k 3))
  let c := linearPullback inclusion F
  have value (t : Vec k 3) : eval t c=C t := by
    rw [show eval t c=eval (Fin.append (0:Vec k N) t) F from eval_linearPullback ..,model]
    simp [quadricZeroCentreModel,quad,dot]
  exact ⟨c,homogeneous_linearPullback inclusion hom,value⟩

theorem quadricFullRank_originalRows (centre : Claim.regularTernaryCentre referenceEtale)
    (projection : Claim.projectScalarStrata) (gauss : Claim.quadraticAndScalarSums)
    (N : ℕ) (large : 7≤N) (small : N≤9) :
    ∃ (A b p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
      p₀≤ringChar k → 3<Fintype.card k → ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (M : Mat k N), M.IsSymm → M.rank=N →
      ∀ (B : Fin N → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      0<finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (C : Vec k 3 → k), (∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦
        scalarPiece ψ F {y | (back (m:=N) y : Vec k 3) 0≠0} (fun _ _ a r ↦ a*r*(a+r)≠0)
          (front z) (back z)) A b := by
  obtain ⟨e,zero⟩ := quadricZeroCentre_original_rankInput_rows N large
  obtain ⟨A,b,p,reg⟩ := largeTernary_narrowRegularRows N large small centre projection
  refine ⟨32+A,e+b,p+1,?_⟩
  intro k _ _ _ _ char size F cub full M sym rank B bh pos C model ψ nt
  have det : M.det≠0 := ((mulVec_surjective_iff_isUnit.mp
    (mulVec_surjective_iff_rank_eq_card.mpr (by simpa using rank))).map detMonoidHom).ne_zero
  obtain ⟨c,ch,value⟩ := quadricModel_residualPolynomial F cub M B C model
  have form (x t) : eval (Fin.append x t) F=quadricZeroCentreModel M B (fun z ↦ eval z c) x t := by
    simpa only [value] using model x t
  have first := zero k size F cub full M sym B bh pos (Or.inr gauss) C model ψ nt
  have use := reg k (by omega) ψ nt F cub M sym det B bh c ch form
  have second : fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦ quadricRegularCentreScalarPiece F
      {t : Vec k 3 | t 0≠0} ψ (front (front z)) (front (back z)) (back (front z)) (back (back z))) A b := by
    simpa only [quadricRegularCentre_eq_largeTernary] using use
  simpa only [Nat.cast_add,Nat.cast_ofNat] using quadricCentre_originalRows_add (Nat.cast_nonneg A) F ψ first second

end DimensionGrowth
