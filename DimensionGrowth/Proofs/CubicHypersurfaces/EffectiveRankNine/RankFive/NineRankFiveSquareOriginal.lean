/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquareShear
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquarePlaneRows
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows

/-! The constant-normal-plane sum in the original displacement and
frequency coordinates. The tangential shear preserves the hyperplane
condition at the two endpoints and at their scalar barycentre. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineRankFive_squareOriginal_regularRows (projection : Claim.projectScalarStrata) :
    ∃ (A : ℝ) (b p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p₀<ringChar k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → singularCodim F 3 → ∀ (H : Submodule k (Vec k 9))
      (E : Vec k 9 ≃ₗ[k] (Vec k 6 × Vec k 3)),(∀ v,v∈H ↔ (E v).2 0=0) →
      ∀ (M : Mat k 6),M.IsSymm → M.rank=5 → ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) →
      ∀ (c : Poly k 3),(∀ x t,eval (E.symm (x,t)) F=quadricZeroCentreModel M B (fun z ↦ eval z c) x t) →
      ∀ (e : Vec k 6),(∀ z w : k,quadricZeroCentreOutputs B ![0,z,w]=z^2 • e) →
      ∀ (a : M.mulVecLin.ker),a≠0 → ∀ (γ : k),γ≠0 → (∀ t : Vec k 3,a.val ⬝ᵥ quadricZeroCentreOutputs B t=γ*(t 0)^2) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
        scalarPiece ψ F {x | x∉H} (fun h x s r ↦ s*r*(s+r)≠0 ∧ x+(r/(s+r)) • h∉H) (front z) (back z)) A b := by
  classical
  obtain ⟨A,b,p,nn,rows⟩ := nineRankFive_squarePlane_regularRows projection
  obtain ⟨d,lift⟩ := fitsFifth_scalarPiece_surjectivePullback 9 9 b
  refine ⟨A,d,p,nn,?_⟩
  intro k _ _ _ _ char F hom cod H E hyper M sym rank B bh c model e bound a na γ ng radical ψ nt
  obtain ⟨L,Q,C₀,f,hc,output,ae,af,normal,value⟩ := nineRankFive_squareShear hom E M sym rank B bh c model e bound a na γ ng radical
  let G := linearPullback L.symm.toLinearMap F
  have eq : F=linearPullback L.toLinearMap G := frame_inverse_pullback L F
  have gh := homogeneous_linearPullback L.symm.toLinearMap hom
  have gc := (singularCodim_surjectiveQuotient_of_pullback L.toLinearMap L.surjective eq 3).mp cod
  have std (x : Vec k 6) (t : Vec k 3) : eval (Fin.append x t) G=quadricZeroCentreModel M Q (fun z ↦ eval z C₀) x t := by
    rw [show G=_ from rfl,eval_linearPullback]
    exact value x t
  let O := {x : Vec k 9 | back (m:=6) (n:=3) x 0≠0}
  let keep := fun h x : Vec k 9 ↦ fun s r : k ↦ s*r*(s+r)≠0 ∧ quadricCentreCoefficient (back (m:=6) x) (back (m:=6) h) s r≠0
  have table := rows k char G gh gc M sym rank Q e f output a na ae af C₀ hc std ψ nt
  have hit (v) : v∈H ↔ back (m:=6) (n:=3) (L v) 0=0 := by rw [normal,hyper]
  have masks : {x : Vec k 9 | x∉H}=L.toLinearMap ⁻¹' O := Set.ext fun v ↦ not_congr (hit v)
  have matchKeep : (fun (h x : Vec k 9) (s r : k) ↦ s*r*(s+r)≠0 ∧ x+(r/(s+r)) • h∉H)=
      (fun h x ↦ keep (L.toLinearMap h) (L.toLinearMap x)) := by
    funext h x s r
    apply propext (and_congr_right fun good ↦ ?_)
    rw [hit,map_add,map_smul]
    exact (not_congr (quadricCentre_coefficient_zero_iff (back (m:=6) (L x)) (back (m:=6) (L h)) s r (right_ne_zero_of_mul good))).symm
  have physical (h w : Vec k 9) : quadricRegularCentreScalarPiece G {t : Vec k 3 | t 0≠0} ψ
      (front (n:=3) h) (front (n:=3) w) (back (m:=6) h) (back (m:=6) w)=
      scalarPiece ψ G O keep h w := by
    unfold quadricRegularCentreScalarPiece
    rw [show Fin.append (front (m:=6) (n:=3) h) (back (m:=6) (n:=3) h)=h from Fin.append_castAdd_natAdd,
      show Fin.append (front (m:=6) (n:=3) w) (back (m:=6) (n:=3) w)=w from Fin.append_castAdd_natAdd]
    rfl
  simp_rw [physical] at table
  have lifted := lift k L.toLinearMap L.surjective ψ nt G O ∅ keep A nn (by
    simpa only [Set.mem_empty_iff_false,ite_false] using table)
  rw [masks,matchKeep]
  apply lifted.of_norm_le
  intro z
  rw [←eq]
  by_cases gone : geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) <;> simp [gone]

end DimensionGrowth
