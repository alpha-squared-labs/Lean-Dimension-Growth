/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankTwoHessianRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineOppositeRows
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreTopSupportGeometry
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankTwoHessianMask
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneQuadricOpposite
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient

/-! The single-line count with surface image, opposite scalars on the mixed rank-two quadric. The
Jacobian can have rank at most one only on the binary base plane. Above
a nonzero point of that plane, restriction of the polar to the Jacobian
kernel imposes two independent conditions on the four free displacements. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineOrdinaryRuling
variable {k : Type} [Field k]

private theorem binaryPlane_codim [Infinite k] : codimAtLeast {p : Vec k 4 | p 0=0 ∧ p 1=0} 2 := by
  let P := LinearMap.funLeft k k (![0,1] : Fin 2 → Fin 4)
  have sur := LinearMap.funLeft_surjective_of_injective k k _ (by decide : Function.Injective (![0,1] : Fin 2 → Fin 4))
  have dim := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  refine Or.inr ⟨by decide,(affineDim_mono (T:=(P.ker : Set (Vec k 4))) ?_).trans ?_⟩
  · intro x hx
    change P x=0
    funext i
    fin_cases i <;> first | exact hx.1 | exact hx.2
  · rw [subspace_affineDim,show finrank k P.ker=2 by omega]

theorem rankTwo_displacementRanks [IsAlgClosed k] [NeZero (2:k)] (F : Poly k 8)
    (hom : F.IsHomogeneous 3) (model : rankTwoPresentation F) :
    codimAtLeast {h | (hessian F h).rank≤2} 4 ∧ codimAtLeast {h | (hessian F h).rank<6} 2 := by
  obtain ⟨G,hg,L,sur,values⟩ := rankTwoPresentation_standard model
  let M := rankTwoNormal G hg
  let D := rankTwoNormal_model G hg
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [finrank_prod])).mpr sur,sur⟩
  have form (x) : eval x F=dot (e x).1 (M.mapValue (e x).2)+eval (e x).2 M.residual := values x
  let N := (LinearMap.snd k (Vec k 4) (Vec k 4)).comp e.toLinearMap
  have onto : Function.Surjective N := Prod.snd_surjective.comp e.surjective
  let B := (e.trans (LinearEquiv.prodComm k (Vec k 4) (Vec k 4))).trans (splitEndpointCoordinates k 4 4).symm
  let T := {h : Vec k 8 | h∉N.ker ∧ (hessian F h).rank≤2}
  let Z := B.symm ⁻¹' T
  let S := {p : Vec k 4 | p 0=0 ∧ p 1=0}
  have read (z : Vec k 8) : e (B.symm z)=(back (m:=4) z,front (n:=4) z) := e.apply_symm_apply _
  have zero (h : Vec k 8) (low : (hessian F h).rank<6) : N h∈S := by
    have off := mt (rankTwo_hessianMask F hom G hg e form h).mpr (not_le_of_gt low)
    change (e h).2 0=0 ∧ (e h).2 1=0
    simpa only [not_or,not_not] using off
  have medium : codimAtLeast {h | (hessian F h).rank<6} 2 := codim_subset (fun h lo ↦ zero h lo)
    (codimAtLeast_surjectivePreimage N onto (binaryPlane_codim (k:=k))) (le_refl 2)
  have low (z) (hz : z∈Z) : (jacobian M.outputs (front (n:=4) z)).rank≤1 := by
    have cross := normalModel_displacementCrossRank M F hom e form (B.symm z)
    rw [read] at cross
    have cap : (hessian F (B.symm z)).rank≤2 := hz.2
    change 2*(jacobian M.outputs (front (n:=4) z)).rank≤_ at cross
    omega
  have base (z) (hz : z∈Z) : front (n:=4) z∈S := by
    have h := zero (B.symm z) (hz.2.trans_lt (by decide : 2<6))
    change (e (B.symm z)).2∈S at h
    rwa [read] at h
  have fibre (p : Vec k 4) : dimAtMost {c : Vec k 4 | Fin.append p c∈Z} (2:ℕ) := by
    by_cases hit : ∃ c : Vec k 4,Fin.append p c∈Z
    · obtain ⟨c₀,member⟩ := hit
      have pp (c : Vec k 4) : front (Fin.append p c)=p := funext (Fin.append_left p c)
      have cc (c : Vec k 4) : back (Fin.append p c)=c := funext (Fin.append_right p c)
      have rank := pp c₀ ▸ low _ member
      have off : p∈S := pp c₀ ▸ base _ member
      have val : M.mapValue p=0 := by
        rw [show M.mapValue p=rankTwoValue p from funext (rankTwoForms_eval p)]
        funext i
        fin_cases i <;> simp [rankTwoValue,off.1,off.2]
      apply dimAtMost_subset _ (singleLine_lowJacobian_coefficientDimension M D.singleLine D.nonzeroLevels p val rank
        (fun x ↦ eval x (polar M.residual p)))
      intro c inside
      let h := B.symm (Fin.append p c)
      have eh : e h=(c,p) := (read _).trans (Prod.ext (cc c) (pp c))
      have mem : h∈T := inside
      have nonzero : p≠0 := by
        intro vanish
        exact mem.1 (show (e h).2=0 by rw [eh];exact vanish)
      have jac : jacobian M.outputs p≠0 := by
        intro z
        change jacobian (rankTwoForms k) p=0 at z
        rw [rankTwoJacobian] at z
        have a : p 2=0 := congrFun (congrFun z 3) 0
        have b : p 3=0 := congrFun (congrFun z 3) 1
        exact nonzero (funext fun i ↦ by fin_cases i <;> first | exact off.1 | exact off.2 | exact a | exact b)
      have vanish := normalModel_lowHessian_restriction M F hom e form h (by rw [eh];exact jac) mem.2
      rw [eh] at vanish
      exact fun x hx y hy ↦ (vanish x hx).trans (vanish y hy).symm
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr (fun c h ↦ hit ⟨c,h⟩))
  obtain ⟨_,ct⟩ := hessianRank_offSubspace_constructible F N.ker 2
  have dim := incidence_dimension_over_head Z (complexity_linearPullback B.symm.toLinearMap ct) S
    (segreDim_of_codim (binaryPlane_codim (k:=k))) base fibre
  have cod : codimAtLeast Z 4 := Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=4) dim⟩
  have pre := codimAtLeast_surjectivePreimage B.toLinearMap B.surjective cod
  have eq : B ⁻¹' Z=T := Set.ext fun h ↦ by change B.symm (B h)∈T ↔ h∈T;rw [B.symm_apply_apply]
  change codimAtLeast (B ⁻¹' Z) 4 at pre
  rw [eq] at pre
  have dim := N.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have zeroCod : codimAtLeast (N.ker : Set (Vec k 8)) 4 := Or.inr ⟨by decide,by
    rw [subspace_affineDim,show finrank k N.ker=4 by omega]⟩
  refine ⟨codim_subset ?_ (codimAtLeast_union zeroCod pre) le_rfl,medium⟩
  intro h small
  by_cases z : h∈N.ker
  · exact Or.inl z
  · exact Or.inr ⟨z,small⟩

end DimensionGrowth.SingleLineOrdinaryRuling
