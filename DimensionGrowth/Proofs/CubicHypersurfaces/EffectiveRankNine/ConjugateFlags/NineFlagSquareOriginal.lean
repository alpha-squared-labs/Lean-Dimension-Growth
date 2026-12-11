/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineFlagSquareRegular
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularZeroOutputRows
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroRankOneAllOutputs
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricManyRadicalRows
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricFullRankRegular
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernarySingleTransform

/-! The square binary output in nine variables. The original scalar
normalization and the same two punctured endpoints are retained both
at the regular centre and at first normal coordinate zero. -/

public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.NineRegular

private theorem squareOutputColumns {k : Type} [Field k] [NeZero (2:k)] (e : Vec k 6) (ne : e≠0) :
    let Q (i : Fin 6) : Poly k 3 := C (2*e i)*X 1^2
    (∀ i,(Q i).IsHomogeneous 2) ∧ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction Q)))=1 := by
  intro Q
  let P : Poly k 2 := X 0^2
  have nz : P≠0 := pow_ne_zero _ (X_ne_zero _)
  have cols (i) : quadricZeroCentreRestriction Q i=(2*e i) • P := by
    rw [←tailRestriction_eq Q]
    simp [Q,P,smul_eq_C_mul]
  have eq : Submodule.span k (Set.range (quadricZeroCentreRestriction Q))=k ∙ P := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · rintro _ ⟨i,rfl⟩
      exact (cols i) ▸ Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
    obtain ⟨i,ni⟩ : ∃ i,e i≠0 := by simpa only [ne_eq,funext_iff,Pi.zero_apply,not_forall] using ne
    have unit : 2*e i≠0 := mul_ne_zero (NeZero.ne _) ni
    have hit := (Submodule.span k (Set.range (quadricZeroCentreRestriction Q))).smul_mem (2*e i)⁻¹
      (Submodule.subset_span (Set.mem_range_self i))
    rwa [cols,smul_smul,inv_mul_cancel₀ unit,one_smul] at hit
  exact ⟨fun i ↦ ((isHomogeneous_X k (1:Fin 3)).pow 2).C_mul _,eq ▸ finrank_span_singleton nz⟩

theorem squareNonoppositeRows (gauss : Claim.quadraticAndScalarSums) (moment : Claim.squareOutputMoment)
    (projection : Claim.projectScalarStrata) : ∃ (p₀ b : ℕ) (C₀ : ℝ),0≤C₀ ∧
    ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)],
    p₀<ringChar k → 3<Fintype.card k → ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 →
    ∀ (M : Mat k 6), M.IsSymm → M.det≠0 → ∀ (B : Fin 6 → Poly k 2) (c : Poly k 3),
    (∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 → squareScalarShape B c →
    (∀ x t,eval (Fin.append x t) F=t 0*quad M x+2*dot (fun i ↦ eval ![t 1,t 2] (B i)) x+eval t c) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦ scalarPiece ψ F
      {v | back (m:=6) (n:=3) v 0≠0} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C₀ b := by
  obtain ⟨a,zero⟩ := zeroOutput_rows
  obtain ⟨b,nonzero⟩ := quadricZeroCentre_original_rankOne_nonzero_fitsFifth gauss 6 (by decide)
  obtain ⟨p₀,j,C₀,pos,regular⟩ := regularSquareRows moment projection
  refine ⟨p₀,(a+b)+j,32+C₀,by linarith,?_⟩
  intro k _ _ _ char size F hom eff M sym det B c hb hc shape model ψ nt
  obtain ⟨e,ne,sq⟩ := shape.1
  let Q (i : Fin 6) : Poly k 3 := C (2*e i)*X 1^2
  obtain ⟨qh,rank⟩ := squareOutputColumns e ne
  have normal (x t) : eval (Fin.append x t) F=quadricZeroCentreModel M Q (fun u ↦ eval u c) x t := by
    rw [model]
    have vals : quadricZeroCentreOutputs Q t=2 • (fun i ↦ eval ![t 1,t 2] (B i)) := by
      funext i
      simp [Q,quadricZeroCentreOutputs,sq,mul_assoc]
    rw [quadricZeroCentreModel,vals]
    simp [dot,Finset.mul_sum,mul_assoc]
  have first := zero k F hom M sym det Q qh (rank.symm ▸ Nat.zero_lt_one) _ normal ψ nt
  have second := nonzero k size F hom eff M sym Q qh rank _ normal ψ nt
  have allZero := quadricZeroCentre_assemble_outputs F M Q _ normal ψ first second
  have live := regular k char F hom M sym det B c hb hc shape model ψ nt
  apply quadricCentre_originalRows_add pos F ψ allZero
  simp_rw [quadricRegularCentre_eq_largeTernary]
  exact live

end DimensionGrowth.NineRegular
