/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.SkewResidualSegreFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelJointOpenRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelOpenTables
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelResidueEndpoint
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.MaskedEndpointRows
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The single transform and the nonopposite scalar rows on the same original open for the two
skew lines of the count for four normal variables with positive-dimensional base. A quaternary
cubic residual is allowed throughout the two-endpoint trace. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth
open EllipticArtinSchreier

/-- For every eight-variable four-output model through two geometric skew
lines, the original single transform is O(q⁵) and the nonopposite pair
satisfies all six Segre rows. The common deleted locus has codimension
at least two. All constants are uniform in the residual and rulings. -/
theorem twoSkew_jointOpenRows (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : EndpointOrthogonality.OpenEndpointOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) :
    ∃ (p b : ℕ) (C : ℝ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (F : Poly k 8), max 3 p<ringChar k →
      F.IsHomogeneous 3 → geomNormal F 4 4 (fun M ↦ twoSkew M.base) →
      ∃ Z : Set (Vec (Alg k) 8), complexity Z 17 ∧ codimAtLeast Z 2 ∧ ∀ ψ : AddChar k ℂ, ψ≠1 →
        (∀ w, ‖singleFT ψ (centered F {x | ¬geomGrid Z x}) w‖≤C*residueSize k^5) ∧
        rows (fun y : Vec k (8+8) ↦ if front y=0 then 0 else scalarPiece ψ F {x | ¬geomGrid Z x}
          (fun _ _ a r ↦ a*r*(a+r)≠0) (front y) (back y)) segreNonoppositeTable b C := by
  obtain ⟨p,c,cp,single⟩ := eightModel_frameSingle_of_open base ι orth 14
  obtain ⟨r,b,C,_,pair⟩ := trilinear_openEndpointRows base ι orth fourier 14
  refine ⟨max p r,b,max c C,cp.trans_le (le_max_left ..),?_⟩
  intro k _ _ F high hom model
  have char : 3<ringChar k := (le_max_left ..).trans_lt high
  have more := (le_max_right ..).trans_lt high
  have nz (i : ℕ) (lo : 0 < i) (hi : i≤3) : (i:k)≠0 := fun h ↦ (hi.trans_lt char).not_ge
    (Nat.le_of_dvd lo ((ringChar.spec k i).mp h))
  let : NeZero (2:k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  obtain ⟨e,H,M,S,V,defined,tensor,eq,geo,dim⟩ := twoSkew_residueFrame F hom model
  obtain ⟨E,poly,frame,forms,res,mask,size,op,original⟩ :=
    nonzeroOutput_endpointOfFrame (f:=4) (t:=4) char e F hom H M defined eq
  have cod : codimAtLeast {x | M.mapValue x=0} 2 :=
    Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=2) dim⟩
  obtain ⟨Z,cz,dz,grid⟩ := normalOutput_deletedLocus e H M defined cod
  refine ⟨Z,cz,dz,fun ψ nt ↦ ⟨?_,?_⟩⟩
  · intro w
    rw [grid,←poly,←nonzeroOutput_single_grid e H M defined E frame mask ψ nt w]
    exact ((single k ((le_max_left ..).trans_lt more)).1 E M S V forms tensor mask size op ψ nt w).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg (Nat.cast_nonneg _) _))
  · have bound := pair k ((le_max_right ..).trans_lt more) E H M geo forms defined res mask size op ψ nt
    obtain ⟨U,sets,point⟩ := maskedRows (E:=fun h w ↦ E.original ψ h w true)
      (fun h w ↦ by rw [grid]; exact original ψ h w) bound
    refine ⟨U,sets,fun y ↦ ?_⟩
    obtain ⟨a,ha,on,le⟩ := point y
    exact ⟨a,ha,on,le.trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩

/-- The resulting effective-box nonopposite input already meets the
eight-variable quarter-scale budget 5β−j≤19. -/
theorem twoSkew_nonoppositeRows (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : EndpointOrthogonality.OpenEndpointOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) :
    EightVariableNonoppositeRows (fun _ _ _ F ↦ geomNormal F 4 4 (fun M ↦ twoSkew M.base)) := by
  obtain ⟨p,b,C,pos,est⟩ := twoSkew_jointOpenRows base ι orth fourier
  refine ⟨p,17,b,segreNonoppositeTable,C,pos.le,segreNonopposite_quarter,?_⟩
  intro k _ _ F char geo model
  obtain ⟨Z,cx,cd,rows⟩ := est k F char geo.1 model
  exact ⟨Z,cx,cd,fun ψ nt ↦ (rows ψ nt).2⟩

end DimensionGrowth
