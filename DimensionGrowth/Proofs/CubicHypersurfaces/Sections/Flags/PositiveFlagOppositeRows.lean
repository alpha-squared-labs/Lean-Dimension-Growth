/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.ResidueCubicQuotient
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.QuotientAdmissibleOpen
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent

/-! The complete opposite term for the prescribed hyperplane of a positive-output flag in the
quadric-span count in effective rank at least ten. The vertex quotient preserves this hyperplane
and its exceptional shift set. -/

public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The rank and exceptional-translation estimates hold on the same
specified geometric hyperplane as the nonopposite rows. The deleted
endpoint can be any geometric hyperplane. -/
theorem positiveFlag_oppositeTests {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) (full : effective F=n) (large : 9≤n)
    {H : Submodule k (Vec k n)} (pos : positiveBinaryFlag F H) :
    (∀ m, codimAtLeast {h | h∉sectionVertex F H ∧ (hessian F h).rank=m}
      (if Even m then 9-2*m else 7-2*m)) ∧
    ∀ J : Submodule k (Vec k n), finrank k J+1=n →
      codimAtLeast {h | h∉sectionVertex F H ∧ ∀ x∈J, eval (x+h) F=eval x F} 5 := by
  obtain ⟨A,S,R,flag,span,rank,_⟩ := pos
  have ess : 9≤effective F := by rwa [full]
  rcases Nat.eq_or_lt_of_le rank with rfl | high
  · have low := lowHessian_transverseThree hom flag span full large
    have ranks := normalFlag_oppositeRanks hom flag le_rfl span (by omega) low
    exact ⟨ranks,cubicHyperplaneTranslation_codim hom _ (by omega) ranks⟩
  · exact normalFlag_opposite_highRanks hom flag high span ess

/-- At every residue prime of characteristic greater than three, the
unmasked opposite term off the specified section vertex satisfies the
fifth-scale table with constant two. The original cubic is allowed any
number of vertex directions. -/
theorem positiveFlag_oppositeRows_original (fullRows : Claim.fullOppositeRows)
    (n s : ℕ) (large : 9≤s) : ∃ b, ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n)
      (ψ : AddChar k ℂ), 3<ringChar k → ψ≠1 → geoForm 3 F → effective F=s → singularCodim F 3 →
      ∀ H : Submodule k (Vec k n), positiveBinaryFlag (geometric F) (baseSpace H) →
        fitsFifth (fun z : Vec k (n+n) ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z)
          then 0 else scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a=-r) (front z) (back z)) 2 b := by
  obtain ⟨bound,rows⟩ := fullRows s large
  obtain ⟨b,lift⟩ := fitsFifth_scalarPiece_surjectivePullback s n bound
  refine ⟨b,?_⟩
  intro k _ _ F ψ char nontriv geo eff codim H pos
  have nz (j : ℕ) (lo : 0<j) (hi : j≤3) : (j:k)≠0 := fun zero ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k j).mp zero))
  let : NeZero (2:k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  let φ := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (3:k))⟩
  obtain ⟨G,L,J,split,eq,full,geoG⟩ := residueCubic_effectiveQuotient char geo eff
  have onto : Function.Surjective L := fun y ↦ ⟨J y,split y⟩
  let H₀ := H.map L
  obtain ⟨saturated,posG⟩ := positiveFlag_originalHyperplaneQuotient L onto eq geo.1 codim H pos
  change H=H₀.comap L at saturated
  have tests := positiveFlag_oppositeTests (geoG.1.map φ) ((effective_baseChange (E:=Alg k) G).trans full) large posG
  let V₀ := sectionVertexSpace (geometric G) (baseSpace H₀)
  let E := {h : Vec k s | geomGrid (V₀:Set _) h}
  let keep := fun (_ _ : Vec k s) (a r : k) ↦ r≠0 ∧ a=-r
  have quotient := rows k G ψ V₀ geoG.1 full nontriv (by omega) tests.1
  have original := lift k L onto ψ nontriv G Set.univ E keep 2 (by norm_num) quotient
  have exceptional (h : Vec k n) : geomGrid (sectionVertex (geometric F) (baseSpace H)) h ↔ L h∈E := by
    rw [saturated]
    exact geomGrid_sectionVertex_surjectiveQuotient L onto eq H₀ h
  have same : (fun z : Vec k (n+n) ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z)
          then 0 else scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a=-r) (front z) (back z)) =
      (fun z ↦ if L (front z)∈E then 0 else scalarPiece ψ (linearPullback L G) (L ⁻¹' Set.univ)
        (fun h x ↦ keep (L h) (L x)) (front z) (back z)) := by
    funext z
    rw [if_congr (exceptional (front z)) rfl rfl,eq,Set.preimage_univ]
  exact same ▸ original

end DimensionGrowth
