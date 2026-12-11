/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImagePolarRestriction
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineOppositeRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeGradientPairs
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! At a nonzero normal differential, a Hessian of rank at most two
forces the whole remaining form to vanish on the Jacobian kernel. The
result has codimension five on all finite-base small images. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.NormalForms
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] {f n : ℕ}

private theorem joint_lowRank (M : NormalForms k 4 f) (finite : M.base.Finite) (four : 4≤f)
    (P : Vec k 4 → Vec k 4 → k) (Z : Set (Vec k (4+f))) {b : ℕ} (cz : complexity Z b)
    (low : ∀ z∈Z,(jacobian M.outputs (front (n:=f) z)).rank≤1)
    (restrict : ∀ z∈Z,back (m:=4) z∈constantPhaseFrequencies (P (front z)) M.mapValue
      (jacobian M.outputs (front (n:=f) z)).mulVecLin.ker) :
    codimAtLeast Z 5 := by
  let N := LinearMap.funLeft k k (Fin.castAdd f : Fin 4 → Fin (4+f))
  let B := N ⁻¹' M.fiber 0
  let T : Chart k 4 := ⟨List.ofFn M.outputs,[]⟩
  have carrier : T.carrier=M.fiber 0 := by ext x;simp [T,Chart.carrier,fiber,mapValue,funext_iff]
  obtain ⟨c,ct⟩ := T.exists_bound
  have cb := complexity_linearPullback N (carrier ▸ Chart.complexity_carrier ct)
  obtain ⟨_,compl⟩ := constructibleComplement_bound (4+f) _
  have fib (on : Bool) (p : Vec k 4) :
      dimAtMost {c : Vec k f | Fin.append p c∈Z ∧ (if on then Fin.append p c∈B else Fin.append p c∉B)}
        ((if on then f-2 else f-3 : ℕ):ℤ) := by
    by_cases hit : ∃ c : Vec k f,Fin.append p c∈Z ∧ (if on then Fin.append p c∈B else Fin.append p c∉B)
    swap
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun c h ↦ hit ⟨c,h⟩)
    obtain ⟨c₀,hz,branch⟩ := hit
    have pp (c : Vec k f) : front (Fin.append p c)=p := funext (Fin.append_left p c)
    have cc (c : Vec k f) : back (Fin.append p c)=c := funext (Fin.append_right p c)
    let J := (jacobian M.outputs p).mulVecLin
    let U := outputDirections M.mapValue J.ker
    have rk : (jacobian M.outputs p).rank≤1 := pp c₀ ▸ low _ hz
    have cost : (if on then 2 else 3)≤finrank k U := by
      cases on
      · have nz : M.mapValue p≠0 := by
          intro z
          apply branch
          change M.mapValue (front (Fin.append p c₀))=0
          rwa [pp]
        have upper := M.nonzeroValue_restrictionRank p nz rk
        change f≤finrank k U+1 at upper
        change 3≤finrank k U
        omega
      · have upper := M.finiteBase_restrictionRank finite J.ker
        change finrank k J.ker≤finrank k U+1 at upper
        have sum := J.finrank_range_add_finrank_ker
        rw [show finrank k J.range=(jacobian M.outputs p).rank from finrank_range_mulVecLin _,finrank_fin_fun] at sum
        change 2≤finrank k U
        omega
    apply dimAtMost_subset (T:=constantPhaseFrequencies (P p) M.mapValue J.ker)
    · intro c hc
      simpa only [pp,cc] using restrict (Fin.append p c) hc.1
    rcases constantPhaseFrequencies_codim (P p) M.mapValue J.ker with empty|⟨_,bound⟩
    · exact Or.inl empty
    · apply dimAtMost_of_affineDim_le
      apply bound.trans
      change ((f-finrank k U:ℕ):WithBot ℕ∞)≤_
      cases on <;> exact_mod_cast Nat.sub_le_sub_left cost f
  have zero : dimAtMost (Z∩B) ((1+(f-2):ℕ):ℤ) := by
    apply incidence_dimension_over_head _ (cz.inter cb) _ (normalForms_finiteBase_fibers M finite 0) (fun z hz ↦ hz.2)
    exact fib true
  have other : dimAtMost (Z∩Bᶜ) ((2+(f-3):ℕ):ℤ) := by
    apply incidence_dimension_over_head _ (cz.inter (compl k _ cb)) _ (M.finiteBase_jacobianRank_addOne finite 1)
      (fun z hz ↦ low z hz.1)
    exact fib false
  rw [show 1+(f-2)=4+f-5 by omega] at zero
  rw [show 2+(f-3)=4+f-5 by omega] at other
  refine Or.inr ⟨by omega,affineDim_le_of_dimAtMost (dimAtMost_subset ?_ (dimAtMost_union zero other))⟩
  intro z hz
  by_cases atBase : z∈B
  · exact Or.inl ⟨hz,atBase⟩
  · exact Or.inr ⟨hz,atBase⟩

/-- On the entire non-radical part of the normal displacement, rank
at most two costs five in the original, unrestricted coefficient variables. -/
theorem finiteBase_nonradical_lowHessian (M : NormalForms k 4 f) (finite : M.base.Finite) (four : 4≤f)
    (F : Poly k n) (hom : F.IsHomogeneous 3) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual) :
    codimAtLeast {h | jacobian M.outputs (e h).2≠0 ∧ (hessian F h).rank≤2} 5 := by
  let E := (e.trans (LinearEquiv.prodComm k (Vec k f) (Vec k 4))).trans (splitEndpointCoordinates k 4 f).symm
  let T := {h | jacobian M.outputs (e h).2≠0 ∧ (hessian F h).rank≤2}
  let Z := E.symm ⁻¹' T
  have read (z : Vec k (4+f)) : e (E.symm z)=(back (m:=4) z,front (n:=f) z) := e.apply_symm_apply _
  let N := (LinearMap.snd k (Vec k f) (Vec k 4)).comp e.toLinearMap
  obtain ⟨d,czero⟩ := M.outputRank_eq_constructible 0
  obtain ⟨a,compl⟩ := constructibleComplement_bound 4 d
  obtain ⟨b,hess⟩ := hessianRankLt_complexity n 3
  have ct : ∃ b,complexity T b := by
    refine ⟨(n+a)+b+(n+a)*b,?_⟩
    convert (complexity_linearPullback N (compl k _ czero)).inter (hess k F hom) using 1
    ext h
    change (_≠0 ∧ _) ↔ (¬(jacobian M.outputs (N h)).rank=0 ∧ _)
    have zero (A : Matrix (Fin f) (Fin 4) k) : A.rank=0 ↔ A=0 := by
      rw [←finrank_range_mulVecLin,Submodule.finrank_eq_zero,LinearMap.range_eq_bot]
      exact ⟨fun h ↦ Matrix.mulVecLin_injective (by simpa using h),fun h ↦ by simp [h]⟩
    exact and_congr (not_congr (zero _).symm) Nat.lt_succ_iff.symm
  obtain ⟨_,cz⟩ := ct
  have rank (z) (hz : z∈Z) : (jacobian M.outputs (front (n:=f) z)).rank≤1 := by
    have cross := normalModel_displacementCrossRank M F hom e form (E.symm z)
    rw [read] at cross
    have cap : (hessian F (E.symm z)).rank≤2 := hz.2
    change 2*(jacobian M.outputs (front (n:=f) z)).rank≤_ at cross
    omega
  have codes := M.joint_lowRank finite four (fun p x ↦ eval x (polar M.residual p)) Z
    (complexity_linearPullback E.symm.toLinearMap cz) rank (by
      intro z hz
      have van := normalModel_lowHessian_restriction M F hom e form (E.symm z) hz.1 hz.2
      rw [read] at van
      exact fun x hx y hy ↦ (van x hx).trans (van y hy).symm)
  have back := codimAtLeast_surjectivePreimage E.toLinearMap E.surjective codes
  have eq : E ⁻¹' Z=T := Set.ext fun h ↦ by change E.symm (E h)∈T ↔ h∈T;rw [E.symm_apply_apply]
  change codimAtLeast (E ⁻¹' Z) 5 at back
  rwa [eq] at back

end DimensionGrowth.NormalForms
