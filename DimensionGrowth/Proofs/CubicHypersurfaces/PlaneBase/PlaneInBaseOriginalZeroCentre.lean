/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseZeroCentreRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseMarkedEndpoint
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.ScalarPieceQuotientRows
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.FlagFieldsOfDefinition

/-! The `Claim.planeInBase` zero-centre estimates on the whole original residue grid,
with the endpoint and barycentre masks expressed by intrinsic Hessian rank. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem planeBase_originalZeroCentreThird {n : ℕ} (room : 8≤n) :
    ∀ a∈quotientFrequencyTable (n-8) planeBase_zeroCentreTable,
      (1+(1:ℝ)/3)*a.1-(1/3)*a.2≤(n:ℝ)-3-1/3 := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|mem
  · norm_num;linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  have bounds := planeBase_zeroCentreThird e he
  simp only [Nat.cast_add,Nat.cast_sub room,Nat.cast_ofNat]
  linarith

/-- Full original displacement and frequency coordinates. Both endpoint
Hessians have rank eight; the barycentre has rank at most five. -/
theorem planeBase_originalZeroCentreRows_of_ratio {H : EtaleData}
    (ratio : Claim.cubicRatio H) (trace : Claim.traceAndWeights H) (betti : Claim.uniformBetti H)
    (n : ℕ) :
    ∃ (p₀ b : ℕ) (A : ℝ),0<A ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ F : Poly k n,geoForm 3 F → singularCodim F 3 →
      (geomNormal F 4 4 fun M ↦ containsPlane M.base) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 →
      rows (fun z : Vec k (n+n) ↦ scalarPiece ψ F {x | (hessian F x).rank=8}
        (fun h x b r ↦ b*r*(b+r)≠0 ∧ (hessian F (x+(r/(b+r)) • h)).rank≤5) (front z) (back z))
        (quotientFrequencyTable (n-8) planeBase_zeroCentreTable) b A := by
  obtain ⟨p,c,A,pos,table⟩ := planeBase_zeroCentreRows_of_ratio ratio trace betti
  obtain ⟨d,lift⟩ := scalarPiece_quotientRows 8 n c
  refine ⟨max 3 p,d,A,pos,?_⟩
  intro k _ _ large F geo cod shape ψ nt
  have tame : 3<ringChar k := (le_max_left ..).trans_lt large
  obtain ⟨_,G,L,onto,eq,geoG,shapeG⟩ := planeBase_residueQuotient F tame geo shape
  have codG := (singularCodim_surjectiveQuotient_of_pullback L onto eq 3).mp cod
  obtain ⟨Y,marked,small⟩ := table k ((le_max_right ..).trans_lt large) G geoG.1 codG shapeG
  obtain ⟨D⟩ := planeBase_originalEndpoint F tame geo shape
  let η := algebraMap k (Alg k)
  have low (x : Vec k n) : Y (L x)=0 ↔ (hessian F x).rank≤5 := by
    have rk : (hessian (geometric G) (extendVec η (L x))).rank=(hessian F x).rank := by
      rw [geometric,mappedHessian,mappedMatrix_rank,eq,cubicHessian_rank_surjectivePullback _ onto geoG.1]
    rw [←rk,←marked]
    change L x∈Y.ker ↔ L x∈planeFieldPoints k (baseSpace Y.ker)
    rw [show planeFieldPoints k (baseSpace Y.ker)=Y.ker from planeFieldPoints_extension (L:=Alg k) Y.ker]
  have opened : L ⁻¹' {x | Y x≠0}={x | (hessian F x).rank=8} := by
    ext x
    change Y (L x)≠0 ↔ _
    exact ⟨fun hx ↦ D.outside x (fun inside ↦ hx ((low x).mpr ((D.marked x).mp inside))),
      fun hi dead ↦ by have lo := (low x).mp dead;change (hessian F x).rank=8 at hi;omega⟩
  let keep := fun (h x : Vec k 8) (b r : k) ↦ b*r*(b+r)≠0 ∧ Y (x+(r/(b+r)) • h)=0
  have masks : (fun h x ↦ keep (L h) (L x))=fun h x b r ↦ b*r*(b+r)≠0 ∧ (hessian F (x+(r/(b+r)) • h)).rank≤5 := by
    funext h x b r
    apply propext
    dsimp only [keep]
    rw [←map_smul,←map_add,low]
  have original := lift k L onto ψ nt G {x | Y x≠0} keep A planeBase_zeroCentreTable pos.le (small ψ nt)
  rwa [←eq,opened,masks] at original

theorem planeBase_originalZeroCentreRows (n : ℕ) :
    ∃ (p₀ b : ℕ) (A : ℝ),0<A ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ F : Poly k n,geoForm 3 F → singularCodim F 3 →
      (geomNormal F 4 4 fun M ↦ containsPlane M.base) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 →
      rows (fun z : Vec k (n+n) ↦ scalarPiece ψ F {x | (hessian F x).rank=8}
        (fun h x b r ↦ b*r*(b+r)≠0 ∧ (hessian F (x+(r/(b+r)) • h)).rank≤5) (front z) (back z))
        (quotientFrequencyTable (n-8) planeBase_zeroCentreTable) b A :=
  planeBase_originalZeroCentreRows_of_ratio CubicRatio.cubicRatio_proved
    Deligne.referenceEtale_traceAndWeights referenceEtale_uniformBetti n

end DimensionGrowth
