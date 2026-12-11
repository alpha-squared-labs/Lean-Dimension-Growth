/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricManyRadicalRows
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricUnfactoredRemainingRows
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricGroundFlagRows
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator

/-! The regular-centre fibre estimates in the original residue coordinates
of a descended span. Fourteen effective coordinates cover all transverse ranks. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

def quadricTernaryRange (N R : ℕ) : Prop :=
  N+19≤3*R ∨ R<N ∧ N+13≤3*R ∨ R+4≤N ∧ N+7≤3*R ∨ R+6≤N ∧ N+1≤3*R ∨ 11≤N

/-- Transport a fifth-scale table in a descended normal block to the actual
displacement, frequency, prescribed hyperplane and section-vertex test. -/
theorem quadricBlockRows_to_descended_atChar (N a p₀ : ℕ) (K : ℝ) (kp : 0≤K) (P : ℕ → Prop)
    (new : ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)], p₀≤ringChar k → 3<Fintype.card k →
      ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (M : Mat k N), M.IsSymm → P M.rank →
      ∀ (B : Fin N → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      0<finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (C : Vec k 3 → k), (∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦
        scalarPiece ψ F {y | (back (m:=N) y : Vec k 3) 0≠0} (fun _ _ a r ↦ a*r*(a+r)≠0)
          (front z) (back z)) K a) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
      p₀≤ringChar k → 3<Fintype.card k → ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (H U : Submodule k (Vec k (N+3))) (A : Submodule (Alg k) (Vec (Alg k) (N+3))) (R : ℕ),
      normalFlag (geometric F) A (baseSpace U) (baseSpace H) R → finrank k U=N →
      (∃ d∈baseSpace U, ∃ x∈baseSpace H, eval x (polar (geometric F) d)≠0) → (N≤R+6 → P R) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | x∉H} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) K b := by
  classical
  obtain ⟨b,lift⟩ := fitsFifth_scalarPiece_surjectivePullback (N+3) (N+3) a
  refine ⟨b,?_⟩
  intro k _ _ _ _ _ char size F hom full H U A R flag width positive range ψ nt
  obtain ⟨D,ground⟩ := normalFlag_ground_of_span hom flag
  have pos := normalFlag_positive_ground hom ground.2.1 positive
  obtain ⟨E,M,B,C,sym,rank,bh,_,span,hyper,model,output⟩ := normalFlag_quadricBlockFrame hom ground width
  let L := E.trans (splitEndpointCoordinates k N 3).symm
  let J := L.symm
  let G := linearPullback J.toLinearMap F
  have eq : F=linearPullback L.toLinearMap G := frame_inverse_pullback L F
  have eff : effective G=N+3 := le_antisymm (effective_le_variables G)
    (full.symm.le.trans (eq ▸ effective_pullback_le_effective L.toLinearMap G))
  have cub := homogeneous_linearPullback J.toLinearMap hom
  have std (x t) : eval (Fin.append x t) G=quadricZeroCentreModel M B (fun u ↦ eval u C) x t := by
    rw [show G=_ from rfl,eval_linearPullback]
    have inv : J (Fin.append x t)=E.symm (x,t) := by
      change E.symm ((splitEndpointCoordinates k N 3) ((splitEndpointCoordinates k N 3).symm (x,t)))=_
      rw [LinearEquiv.apply_symm_apply]
    exact inv ▸ model x t
  have nullity := (quadricCentre_radical_le_six M B bh (quadricZeroCentre_tangentEssential_of_effective size G cub eff M sym B _ std)).2
  have more : P M.rank := rank ▸ range (by omega)
  have table := new k char size G cub eff M sym more B bh (blockOutput_positive hom ground pos E B span hyper output) _ std ψ nt
  let Q := {y : Vec k (N+3) | (back (m:=N) y : Vec k 3) 0≠0}
  let keep := fun (_ _ : Vec k (N+3)) (a r : k) ↦ a*r*(a+r)≠0
  have bound := lift k L.toLinearMap L.surjective ψ nt G Q ∅ keep K kp (by simpa [Q,keep] using table)
  have mask : {x | x∉H}=L ⁻¹' Q := by
    ext v
    change (v∉H) ↔ (Fin.append (E v).1 (E v).2) ((0 : Fin 3).natAdd N)≠0
    rw [Fin.append_right,hyper]
  rw [mask]
  apply bound.of_norm_le
  intro z
  rw [←eq]
  by_cases gone : geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) <;> simp [gone,keep]

/-- Transport a fifth-scale table in a descended normal block to the actual
displacement, frequency, prescribed hyperplane and section-vertex test. -/
theorem quadricBlockRows_to_descended (N a : ℕ) (K : ℝ) (kp : 0≤K) (P : ℕ → Prop)
    (new : ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3<Fintype.card k →
      ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (M : Mat k N), M.IsSymm → P M.rank →
      ∀ (B : Fin N → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      0<finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (C : Vec k 3 → k), (∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦
        scalarPiece ψ F {y | (back (m:=N) y : Vec k 3) 0≠0} (fun _ _ a r ↦ a*r*(a+r)≠0)
          (front z) (back z)) K a) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
      3<Fintype.card k → ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (H U : Submodule k (Vec k (N+3))) (A : Submodule (Alg k) (Vec (Alg k) (N+3))) (R : ℕ),
      normalFlag (geometric F) A (baseSpace U) (baseSpace H) R → finrank k U=N →
      (∃ d∈baseSpace U, ∃ x∈baseSpace H, eval x (polar (geometric F) d)≠0) → (N≤R+6 → P R) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | x∉H} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) K b := by
  obtain ⟨b,table⟩ := quadricBlockRows_to_descended_atChar N a 0 K kp P (fun k _ _ _ _ _ ↦ new k)
  exact ⟨b,fun k _ _ _ _ _ ↦ table k (Nat.zero_le _)⟩

theorem quadricTernaryRange_originalRows (gauss : Claim.quadraticAndScalarSums) (N : ℕ) (large : 7≤N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
      3<Fintype.card k → ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (H U : Submodule k (Vec k (N+3))) (A : Submodule (Alg k) (Vec (Alg k) (N+3))) (R : ℕ),
      normalFlag (geometric F) A (baseSpace U) (baseSpace H) R → finrank k U=N →
      (∃ d∈baseSpace U, ∃ x∈baseSpace H, eval x (polar (geometric F) d)≠0) → quadricTernaryRange N R →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | x∉H} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) 40 b := by
  classical
  obtain ⟨a,new⟩ := quadricManyRadical_original_fitsFifth gauss N large
  obtain ⟨b,lift⟩ := quadricBlockRows_to_descended N a 40 (by norm_num) (fun R ↦ R+4≤N ∧ N+7≤3*R ∨ R+6≤N ∧ N+1≤3*R) new
  obtain ⟨d,old⟩ := quadricGroundFlag_fixedRows N large
  refine ⟨max d b,?_⟩
  intro k _ _ _ _ _ size F hom full H U A R flag width positive range ψ nt
  obtain ⟨D,ground⟩ := normalFlag_ground_of_span hom flag
  have pos := normalFlag_positive_ground hom ground.2.1 positive
  by_cases usual : N+19≤3*R ∨ R<N ∧ N+13≤3*R
  · have high : N+19≤3*R ∨ R<N ∧ N+13≤3*R ∨ 16≤N := by omega
    have table := (old k size F hom full D U H R ground width high pos gauss).2 ψ nt
    have eq : {x : Vec k (N+3) | geomGrid {v | v∉baseSpace H} x}={x | x∉H} := by
      ext x
      change x∉planeFieldPoints k (baseSpace H) ↔ x∉H
      rw [show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H]
    rw [eq] at table
    exact (table.enlarge (le_max_left ..)).monoConstant (by norm_num)
  apply (lift k size F hom full H U A R flag width positive ?_ ψ nt).enlarge (le_max_right ..)
  intro nullity
  unfold quadricTernaryRange at range
  omega

end DimensionGrowth
