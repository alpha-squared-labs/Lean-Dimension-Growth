/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourLowJacobian
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightVariableOppositeRows
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImageCoefficientPencil
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseActiveRadicalPolars
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreTopSupportGeometry
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! The count for a maximal linear singular component, opposite scalars. On the marked plane the rank-one
normal stratum has dimension at most one. Each of its translates of the
coefficient pencil cuts out a proper low-rank subset in the four
coefficient displacements, including the shift by the residual polar. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.PlaneConicFour
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]

theorem displacementRanks (M : NormalForms k 4 4) (marked : M.vanishesOnPlaneConic 2)
    (noPlane : ¬containsPlane M.base) (F : Poly k 8) (hom : F.IsHomogeneous 3)
    (model : M.hasModel F) :
    codimAtLeast {h | (hessian F h).rank≤2} 4 ∧ codimAtLeast {h | (hessian F h).rank≤4} 1 := by
  obtain ⟨L,onto,form⟩ := model
  have dims : finrank k (Vec k 8)=finrank k (Vec k 4 × Vec k 4) := by simp [finrank_prod]
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  let N := (LinearMap.snd k (Vec k 4) (Vec k 4)).comp e.toLinearMap
  have cross (h) : 2*(jacobian M.outputs (N h)).rank≤(hessian F h).rank :=
    normalModel_displacementCrossRank M F hom e form h
  have medium : codimAtLeast {h | (hessian F h).rank≤4} 1 := by
    have cod : codimAtLeast {p | (jacobian M.outputs p).rank≤2} 1 :=
      Or.inr ⟨by decide,affineDim_le_of_dimAtMost (jacobianDimensions M marked noPlane 2)⟩
    apply codim_subset _ (codimAtLeast_surjectivePreimage N (Prod.snd_surjective.comp e.surjective) cod) le_rfl
    intro h low
    change (jacobian M.outputs (N h)).rank≤2
    have cap : (hessian F h).rank≤4 := low
    have lower := cross h
    omega
  let E := (e.trans (LinearEquiv.prodComm k (Vec k 4) (Vec k 4))).trans (splitEndpointCoordinates k 4 4).symm
  let T := {h | (hessian F h).rank≤2}
  let Z := E.symm ⁻¹' T
  have read (z : Vec k 8) : e (E.symm z)=(back (m:=4) z,front (n:=4) z) := e.apply_symm_apply _
  obtain ⟨b,ch⟩ := hessianRankLt_complexity 8 3
  have ct : complexity T b := by simpa only [T,Nat.lt_succ_iff] using ch k F hom
  have cz : complexity Z (8+b) := complexity_linearPullback E.symm.toLinearMap ct
  have land (z) (hz : z∈Z) : (jacobian M.outputs (front (n:=4) z)).rank≤1 := by
    have lower := normalModel_displacementCrossRank M F hom e form (E.symm z)
    rw [read] at lower
    change 2*(jacobian M.outputs (front (n:=4) z)).rank≤_ at lower
    have cap : (hessian F (E.symm z)).rank≤2 := hz
    omega
  have fibre (p : Vec k 4) : dimAtMost {c : Vec k 4 | Fin.append p c∈Z} 3 := by
    let D := quadricHessian k 4 (polar M.residual p)
    have cap := M.quadraticPencil_rankCodim D 1 2 (by decide) (jacobianDimensions M marked noPlane)
    apply dimAtMost_subset _ (segreDim_of_codim cap)
    intro c hc
    have coords : e (E.symm (Fin.append p c))=(c,p) := (read _).trans
      (Prod.ext (funext (Fin.append_right p c)) (funext (Fin.append_left p c)))
    have rk := M.normalPencil_rank_le F hom e form (E.symm (Fin.append p c))
    rw [coords,map_add] at rk
    exact rk.trans hc
  have small := incidence_dimension_over_head Z cz _ (rankOneDimension M marked noPlane) land fibre
  have cod : codimAtLeast Z 4 := Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=4) small⟩
  have result := codimAtLeast_surjectivePreimage E.toLinearMap E.surjective cod
  have eq : E ⁻¹' Z=T := Set.ext fun h ↦ by change E.symm (E h)∈T ↔ h∈T;rw [E.symm_apply_apply]
  change codimAtLeast (E ⁻¹' Z) 4 at result
  rw [eq] at result
  exact ⟨result,medium⟩

/-- The unrestricted opposite scalar piece in the original finite
field, before estimating the deleted hyperplanes. -/
theorem oppositeRows :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 8) (ψ : AddChar k ℂ), F.IsHomogeneous 3 → effective F=8 →
      geomNormal F 4 4 (fun M ↦ M.vanishesOnPlaneConic 2 ∧ ¬containsPlane M.base) →
      ψ≠1 → ringChar k≠2 →
      rows (fun z : Vec k (8+8) ↦ if front z=0 then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
        (oppositeRankTable 8 eightVariableOppositeCost) b 2 := by
  obtain ⟨b,use⟩ := eightVariable_oppositeRows
  refine ⟨b,?_⟩
  rintro k _ _ _ _ F ψ hom eff ⟨M,model,marked,noPlane⟩ nt odd
  let K := Alg k
  let : NeZero (2:K) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k K)).mpr (NeZero.ne (2:k))⟩
  obtain ⟨low,mid⟩ := displacementRanks M marked noPlane (geometric F) (hom.map (algebraMap k K)) model
  exact use k F ψ hom eff nt odd low mid

end DimensionGrowth.PlaneConicFour
