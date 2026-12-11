/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedLowShifts
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightVariableOppositeRows
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImageCoefficientPencil
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseActiveRadicalPolars
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourLowJacobian
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreTopSupportGeometry
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! Opposite-scalar shifts on the quarter scale in the count with a base line and isolated points. After
imposing the actual rank-two Hessian condition, the allowed normals lie
on two affine lines. A translate of the coefficient pencil contributes
a further independent restriction. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]

omit [NeZero (2:k)] [NeZero (3:k)] in
private theorem displacementRanks_of_normalLocus (M : NormalForms k 4 4) (F : Poly k 8)
    (hom : F.IsHomogeneous 3) (e : Vec k 8 ≃ₗ[k] (Vec k 4 × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual)
    (strata : ∀ g : ℕ,dimAtMost {p : Vec k 4 | (jacobian M.outputs p).rank≤g} ((g+1:ℕ):ℤ))
    (S : Set (Vec k 4)) (locus : dimAtMost S 1)
    (members : ∀ h : Vec k 8,(hessian F h).rank≤2 → (e h).2∈S) :
    codimAtLeast {h | (hessian F h).rank≤2} 4 ∧ codimAtLeast {h | (hessian F h).rank≤4} 1 := by
  let N := (LinearMap.snd k (Vec k 4) (Vec k 4)).comp e.toLinearMap
  have cross (h) : 2*(jacobian M.outputs (N h)).rank≤(hessian F h).rank :=
    normalModel_displacementCrossRank M F hom e form h
  have medium : codimAtLeast {h | (hessian F h).rank≤4} 1 := by
    have cod : codimAtLeast {p | (jacobian M.outputs p).rank≤2} 1 :=
      Or.inr ⟨by decide,affineDim_le_of_dimAtMost (strata 2)⟩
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
  have fibre (p : Vec k 4) : dimAtMost {c : Vec k 4 | Fin.append p c∈Z} 3 := by
    let D := quadricHessian k 4 (polar M.residual p)
    have cap := M.quadraticPencil_rankCodim D 1 2 (by decide) strata
    apply dimAtMost_subset _ (segreDim_of_codim cap)
    intro c hc
    have coords : e (E.symm (Fin.append p c))=(c,p) := (read _).trans
      (Prod.ext (funext (Fin.append_right p c)) (funext (Fin.append_left p c)))
    have rk := M.normalPencil_rank_le F hom e form (E.symm (Fin.append p c))
    rw [coords,map_add] at rk
    exact rk.trans hc
  have total : dimAtMost Z 4 := incidence_dimension_over_head (a:=1) (d:=3) Z cz S locus (fun z hz ↦ by
    have ep : (e (E.symm z)).2=front (n:=4) z := congrArg Prod.snd (read z)
    rw [←ep]
    exact members (E.symm z) hz) fibre
  have cod : codimAtLeast Z 4 := Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=4) total⟩
  have result := codimAtLeast_surjectivePreimage E.toLinearMap E.surjective cod
  have eq : E ⁻¹' Z=T := Set.ext fun h ↦ by change E.symm (E h)∈T ↔ h∈T;rw [E.symm_apply_apply]
  change codimAtLeast (E ⁻¹' Z) 4 at result
  rw [eq] at result
  exact ⟨result,medium⟩

theorem contractedDisplacementRanks (M : NormalForms k 4 4) (gen : M.genericallyFinite)
    (U : Submodule k (Vec k 4)) (two : finrank k U=2) (line : linearPoints U⊆M.base)
    (fin : (M.base \ linearPoints U).Finite) (y : Vec k 4) (ny : y≠0) (surface : 2≤affineDim (M.fiber y))
    (F : Poly k 8) (hom : F.IsHomogeneous 3) (small : dimAtMost (singularCone F) 4) (model : M.hasModel F) :
    codimAtLeast {h | (hessian F h).rank≤2} 4 ∧ codimAtLeast {h | (hessian F h).rank≤4} 1 := by
  obtain ⟨L,onto,form⟩ := model
  have dims : finrank k (Vec k 8)=finrank k (Vec k 4 × Vec k 4) := by simp [finrank_prod]
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  obtain ⟨J,v,s,inj,sub,nv,_,square,roots⟩ := contractedPlane_of_surface M (by decide) U two line fin y ny surface
  let w := s • y
  have square' (z) : M.mapValue (J z)=(v ⬝ᵥ z)^2 • w := by rw [square,smul_smul,mul_comm]
  have restriction (i) : ∃ c : k,∀ z,eval (J z) (M.outputs i)=c*(v ⬝ᵥ z)^2 :=
    ⟨w i,fun z ↦ (congrFun (square' z) i).trans (mul_comm ..)⟩
  let A := vecMulVec v v
  have plane (i) : ∃ c : k,∀ z,eval (J z) (M.outputs i)=c*quad A z := by simpa only [A,squareQuad] using restriction i
  have sym : A.IsSymm := IsSymm.ext fun _ _ ↦ mul_comm ..
  have three : finrank k J.range=3 := (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun ..)
  have rankTwo (p) := (PlaneConicFour.markedPlane_iff_lowRank M J A inj sym plane p).mpr
  obtain ⟨V,vd,normal⟩ := contractedLowNormal M U (contracted_noBasePlane M U two fin) J v inj restriction roots nv
  obtain ⟨D,dd,critical⟩ := contractedCriticalShifts M gen U two J inj sub v nv w square' roots F hom e form small
  have strata := contractedJacobianDimensions M gen U V J.range two vd three normal rankTwo
  have locus : dimAtMost ((D : Set (Vec k 4))∪(V : Set (Vec k 4))) 1 := dimAtMost_union
    (S:=(D : Set (Vec k 4))) (T:=(V : Set (Vec k 4))) (d:=1) (PlaneConicFour.subspaceDim D dd) (PlaneConicFour.subspaceDim V vd)
  apply displacementRanks_of_normalLocus M F hom e form strata ((D : Set (Vec k 4))∪(V : Set (Vec k 4))) locus
  intro h low
  have cross := normalModel_displacementCrossRank M F hom e form h
  have jac : (jacobian M.outputs (e h).2).rank≤1 := by omega
  exact (normal _ jac).elim (fun base ↦ Or.inl (critical h base low)) Or.inr

end DimensionGrowth.LinePoint
