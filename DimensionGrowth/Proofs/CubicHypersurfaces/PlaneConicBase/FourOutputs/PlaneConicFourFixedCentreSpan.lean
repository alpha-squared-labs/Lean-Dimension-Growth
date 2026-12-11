/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourCentreDimensions
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveZeroCentreSpan
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierTopSupport

/-! The fixed-scale nonzero conic level in the count for a maximal linear singular component. The first
endpoint alone supplies four directions. They are read in the original
normal coordinates, even when the marking is defined only geometrically. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth.PlaneConicFour

variable {k : Type} [Field k] {n : ℕ}
local notation "Ω" => Alg k

def endpointCoefficients (E : Endpoint k n 4 4) (p : Vec Ω 4) (z : Vec Ω (4+2)) : Vec Ω (4+4) :=
  Fin.append (back (m:=4) z 1 • endpointOutputValue E (front (n:=2) z+p)) (front (n:=2) z)

/-- A three-dimensional subset of a fixed-scale slice at nonzero
conic level uses all four independent normal directions. -/
theorem fixedCentre_fourDirections [NeZero (2:Ω)] (E : Endpoint k n 4 4)
    (e : Vec Ω 4 ≃ₗ[Ω] Vec Ω 4) (p : Vec Ω 4) (U α : Ω) (A : Mat Ω 3)
    (nonzero : ∃ Y,quad A Y≠0) (off : (e.symm p) 0≠0) (nu : U≠0) (na : α≠0)
    (S : Set (Vec Ω (4+2))) (cx : ∃ b,complexity S b) (large : 3≤affineDim S)
    (points : ∀ z∈S,∃ (ρ : Ω) (Z : Vec Ω 3),ρ≠0 ∧
      z=Fin.append (e (Fin.cons 0 Z)-ρ • p) ![U/ρ,U/(1-ρ)] ∧ quad A Z=α*ρ*(1-ρ)) :
    4≤finrank Ω (outputDirections (endpointCoefficients E p) S) := by
  let K := Alg k
  let P := splitEndpointCoordinates K 4 2
  let A₀ := P.trans ((e.symm.prodCongr (LinearEquiv.refl K (Vec K 2))).trans P.symm)
  let T := A₀.symm ⁻¹' S
  have cxT : ∃ b,complexity T b := by
    obtain ⟨b,cs⟩ := cx
    exact ⟨_,complexity_linearPullback A₀.symm.toLinearMap cs⟩
  have dimT : affineDim T=affineDim S := by
    change affineDim (A₀.symm.toLinearMap ⁻¹' S)=affineDim S
    rw [affineDim_surjection_preimage _ A₀.symm.surjective,LinearEquiv.ker,finrank_bot,Nat.cast_zero,add_zero]
  have convertPoints (z) (hz : z∈T) : ∃ (ρ : K) (Z : Vec K 3),ρ≠0 ∧
      z=Fin.append (Fin.cons 0 Z-ρ • (e.symm p)) ![U/ρ,U/(1-ρ)] ∧ quad A Z=α*ρ*(1-ρ) := by
    obtain ⟨r,Z,nr,eq,level⟩ := points (A₀.symm z) hz
    refine ⟨r,Z,nr,?_ ,level⟩
    have head (u : Vec K 4) (a : Vec K 2) : P (Fin.append u a)=(u,a) :=
      Prod.ext (funext (Fin.append_left u a)) (funext (Fin.append_right u a))
    have tail (u : Vec K 4) (a : Vec K 2) : P.symm (u,a)=Fin.append u a := P.symm_apply_eq.mpr (head u a).symm
    let u := e (Fin.cons 0 Z)-r • p
    let a : Vec K 2 := ![U/r,U/(1-r)]
    have image := congrArg A₀ (show A₀.symm z=Fin.append u a from eq)
    rw [A₀.apply_symm_apply] at image
    change z=P.symm (e.symm (P (Fin.append u a)).1,(P (Fin.append u a)).2) at image
    rw [head,tail] at image
    dsimp only [u] at image
    rw [map_sub,map_smul,e.symm_apply_apply] at image
    exact image
  have full := planeConicFive_zeroCentre_normalDirections (e.symm p) U α A nonzero off nu na
    T cxT (dimT ▸ large) convertPoints
  let B := LinearMap.funLeft K K (Fin.natAdd 4 : Fin 4 → Fin (4+4))
  let R := e.symm.toLinearMap.comp B
  let D := endpointCoefficients E p
  let W := outputDirections D S
  have keep (z : Vec K (4+2)) : R (D (A₀.symm z))=front (n:=2) z := by
    have backD (t : Vec K (4+2)) : B (D t)=front (n:=2) t := funext (Fin.append_right _ _)
    change e.symm (B (D (A₀.symm z)))=_
    rw [backD]
    change e.symm (P (A₀.symm z)).1=(P z).1
    have frame : P (A₀ (A₀.symm z))=(e.symm (P (A₀.symm z)).1,(P (A₀.symm z)).2) :=
      P.apply_symm_apply _
    calc
      _ = (P (A₀ (A₀.symm z))).1 := (congrArg Prod.fst frame).symm
      _ = (P z).1 := by rw [A₀.apply_symm_apply]
  have included : outputDirections (front (m:=4) (n:=2)) T≤W.map R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    refine ⟨D (A₀.symm x)-D (A₀.symm y),Submodule.subset_span ⟨_,hx,_,hy,rfl⟩,?_⟩
    rw [map_sub,keep,keep]
  have dim := (Submodule.finrank_mono included).trans (Submodule.finrank_map_le R W)
  rwa [full,finrank_top,finrank_fin_fun] at dim

end DimensionGrowth.PlaneConicFour
