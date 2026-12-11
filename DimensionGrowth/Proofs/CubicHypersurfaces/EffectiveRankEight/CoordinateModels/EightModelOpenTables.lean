/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelResidueEndpoint
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreOpenEndpointRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryOpenEndpointRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelTables
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryOriginalMask
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRationalFrame
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The two original nonopposite scalar tables of the eight-variable endpoint estimates obtained
from geometric open-endpoint orthogonality on the residue-field cubic. -/
public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth
open EllipticArtinSchreier

private theorem maskedRows {k : Type} [Field k] [Fintype k] {n b : ℕ}
    {F : Poly k n} {ψ : AddChar k ℂ} {Z : Set (Vec (Alg k) n)} {E : Vec k n → Vec k n → ℂ}
    {T : List (ℝ × ℕ)} {C : ℝ}
    (eq : ∀ h l, E h l=scalarPiece ψ F {x | ¬geomGrid Z x} (fun _ _ a r ↦ a*r*(a+r)≠0) h l)
    (all : rows (fun y : Vec k (n+n) ↦ E (front y) (back y)) T b C) :
    rows (fun y : Vec k (n+n) ↦ if front y=0 then 0 else
      scalarPiece ψ F {x | ¬geomGrid Z x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front y) (back y)) T b C := by
  obtain ⟨S,geometry,bound⟩ := all
  refine ⟨S,geometry,fun y ↦ ?_⟩
  obtain ⟨a,ha,mem,le⟩ := bound y
  refine ⟨a,ha,mem,?_⟩
  dsimp only at le ⊢
  rw [←eq (front y) (back y)]
  split_ifs
  · simpa using (norm_nonneg _).trans le
  · exact le

/-- All six trilinear and all four five-ternary rows use the rank cutoff
of the residual phase and the geometric shift of the original scalar sum. -/
theorem eightModel_rows_of_openEndpoints (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : EndpointOrthogonality.OpenEndpointOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) : EightModelNonoppositeRows := by
  apply eightModelRows_of_tables segreNonopposite_quarter fiveTernaryNonopposite_quarter
  · obtain ⟨p,b,C,pos,rows⟩ := trilinear_openEndpointRows base ι orth fourier 14
    refine ⟨p,17,b,C,pos.le,?_⟩
    intro k _ _ F high hom det
    have char : 3<ringChar k := (le_max_left ..).trans_lt high
    have nz (i : ℕ) (lo : 0 < i) (hi : i ≤ 3) : (i:k)≠0 := fun h ↦
      (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k i).mp h))
    let : NeZero (2:k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
    let : NeZero (3:k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
    obtain ⟨e,H,M,defined,model,geom,dim⟩ := trilinear_rationalPolynomialFrame F hom det
    obtain ⟨E,_,_,forms,res,mask,size,op,original⟩ :=
      nonzeroOutput_endpointOfFrame (f:=4) (t:=4) char e F hom H M defined model
    have cod : codimAtLeast {x | M.mapValue x=0} 2 :=
      Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=2) dim⟩
    obtain ⟨Z,cz,dz,grid⟩ := normalOutput_deletedLocus e H M defined cod
    refine ⟨Z,cz,dz,fun ψ nt ↦ ?_⟩
    apply maskedRows (E:=fun h l ↦ E.original ψ h l true) (fun h l ↦ by rw [grid]; exact original ψ h l)
    exact rows k ((le_max_right ..).trans_lt high) E H M geom forms defined res mask size op ψ nt
  · obtain ⟨p,b,C,pos,rows⟩ := fiveTernary_openEndpointRows base ι orth fourier 15
    refine ⟨p,17,b,C,pos.le,?_⟩
    intro k _ _ F high hom five
    have char : 3<ringChar k := (le_max_left ..).trans_lt high
    let : NeZero (2:k) := ⟨fun h ↦ (show 2<ringChar k by omega).not_ge
      (Nat.le_of_dvd (by decide) ((ringChar.spec k 2).mp (by simpa using h)))⟩
    obtain ⟨e,H,M,defined,model⟩ := fiveTernary_rationalPolynomialFrame F hom five
    obtain ⟨E,_,_,forms,res,mask,size,op,original⟩ :=
      nonzeroOutput_endpointOfFrame (f:=5) (t:=3) char e F hom H M defined model
    obtain ⟨Z,cz,dz,grid⟩ := fiveTernary_originalMask e H M defined
    refine ⟨Z,cz,dz,fun ψ nt ↦ ?_⟩
    apply maskedRows (E:=fun h l ↦ E.original ψ h l true) (fun h l ↦ by rw [grid]; exact original ψ h l)
    exact rows k ((le_max_right ..).trans_lt high) E H M forms defined res mask size op ψ nt

/-- The sharp count for ternary quadratic systems and rank-one determinant sections in the
original projective height, including all original vertices. -/
theorem ternaryQuadricsOrRankOneSection_of_openEndpoints (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : EndpointOrthogonality.OpenEndpointOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι))
    (six : Claim.sixIndependentTernaryQuadrics) (good : Claim.goodReduction)
    (budget : Claim.arithmeticDisplacementBudget) (diff : Claim.twoPrimeDifference) :
    Claim.ternaryQuadricsOrRankOneSection :=
  ternaryQuadricsOrRankOneSection_of_fiveAndRankOne six
    (eightModel_sharp_of_nonopposite good budget diff (eightModel_rows_of_openEndpoints base ι orth fourier))

end DimensionGrowth
