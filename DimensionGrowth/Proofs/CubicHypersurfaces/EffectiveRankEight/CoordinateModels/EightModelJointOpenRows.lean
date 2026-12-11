/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelFrameSingle
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelOpenTables
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelOpenTables
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightModelNonoppositeReduction
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRationalFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryOriginalMask

/-! Simultaneous single and pair Fourier data of the eight-variable
models, on one explicit deleted locus in the original residue coordinates. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth
open EllipticArtinSchreier

/-- The bounded deleted locus is common to the single endpoint transform
at every frequency and the full table of nonopposite pairs. -/
theorem eightModel_jointOpenRows (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : EndpointOrthogonality.OpenEndpointOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) :
    ∃ (p b : ℕ) (C : ℝ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (F : Poly k 8), max 3 p<ringChar k →
      F.IsHomogeneous 3 → eightEffectiveModel F → ∃ Z : Set (Vec (Alg k) 8), complexity Z 17 ∧ codimAtLeast Z 2 ∧
      ∀ ψ : AddChar k ℂ, ψ≠1 →
        (∀ l, ‖singleFT ψ (centered F {x | ¬geomGrid Z x}) l‖≤C*residueSize k^5) ∧
        rows (fun y : Vec k (8+8) ↦ if front y=0 then 0 else scalarPiece ψ F {x | ¬geomGrid Z x}
          (fun _ _ a r ↦ a*r*(a+r)≠0) (front y) (back y)) (segreNonoppositeTable++fiveTernaryNonoppositeTable) b C := by
  obtain ⟨p,c,cp,single⟩ := eightModel_frameSingle_of_open base ι orth 15
  obtain ⟨r,b,C,_,segre⟩ := trilinear_openEndpointRows base ι orth fourier 14
  obtain ⟨s,d,D,_,five⟩ := fiveTernary_openEndpointRows base ι orth fourier 15
  let cap := max c (max C D)
  have scale (k : Type) [Field k] [Fintype k] : c*residueSize k^5≤cap*residueSize k^5 :=
    mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨max p (max r s),16+b+d,cap,cp.trans_le (le_max_left ..),?_⟩
  intro k _ _ F high hom model
  have char : 3<ringChar k := (le_max_left ..).trans_lt high
  have other := (le_max_right ..).trans_lt high
  have localSingle := single k ((le_max_left ..).trans_lt other)
  have pair := (le_max_right ..).trans_lt other
  have nz (i : ℕ) (lo : 0 < i) (hi : i≤3) : (i:k)≠0 := fun h ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k i).mp h))
  let : NeZero (2:k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  rcases model with det | tern
  · let : NeZero (3:k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
    obtain ⟨e,H₀,M,S,V,defined,tensor,eq,geom,dim⟩ := trilinear_rationalPureFrame F hom det
    let H : NormalForms k 4 4 := {H₀ with residual := 0, cubic := isHomogeneous_zero ..}
    have model (a x) : eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual := by
      exact (eq a x).trans (by change _ = _ + eval x 0; rw [map_zero,add_zero];rfl)
    obtain ⟨E,poly,frame,forms,res,mask,size,op,original⟩ :=
      nonzeroOutput_endpointOfFrame (f:=4) (t:=4) char e F hom H M defined model
    have cod : codimAtLeast {x | M.mapValue x=0} 2 :=
      Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=2) dim⟩
    obtain ⟨Z,cz,dz,grid⟩ := normalOutput_deletedLocus e H M defined cod
    refine ⟨Z,cz,dz,fun ψ nt ↦ ⟨?_,?_⟩⟩
    · intro l
      rw [grid,←poly,←nonzeroOutput_single_grid e H M defined E frame mask ψ nt l]
      exact (localSingle.1 E M S V forms tensor mask (size.enlarge (by decide)) op ψ nt l).trans (scale k)
    · apply rows_extendTable (b:=b) (A:=segreNonoppositeTable) _ (fun _ h ↦ List.mem_append_left _ h) (by omega) (by omega) ((le_max_left ..).trans (le_max_right ..) : C≤cap)
      apply maskedRows (E:=fun h l ↦ E.original ψ h l true) (fun h l ↦ by rw [grid]; exact original ψ h l)
      exact segre k ((le_max_left ..).trans_lt pair) E H M geom forms defined res mask size op ψ nt
  · obtain ⟨e,H,M,defined,model⟩ := fiveTernary_rationalPolynomialFrame F hom tern
    obtain ⟨E,poly,frame,forms,res,mask,size,op,original⟩ :=
      nonzeroOutput_endpointOfFrame (f:=5) (t:=3) char e F hom H M defined model
    obtain ⟨Z,cz,dz,grid⟩ := fiveTernary_originalMask e H M defined
    refine ⟨Z,cz,dz,fun ψ nt ↦ ⟨?_,?_⟩⟩
    · intro l
      rw [grid,←poly,←nonzeroOutput_single_grid e H M defined E frame mask ψ nt l]
      exact (localSingle.2 E M forms mask size op ψ nt l).trans (scale k)
    · apply rows_extendTable (b:=d) (A:=fiveTernaryNonoppositeTable) _ (fun _ h ↦ List.mem_append_right _ h) (by omega) (by omega) ((le_max_right ..).trans (le_max_right ..) : D≤cap)
      apply maskedRows (E:=fun h l ↦ E.original ψ h l true) (fun h l ↦ by rw [grid]; exact original ψ h l)
      exact five k ((le_max_right ..).trans_lt pair) E H M forms defined res mask size op ψ nt

end DimensionGrowth
