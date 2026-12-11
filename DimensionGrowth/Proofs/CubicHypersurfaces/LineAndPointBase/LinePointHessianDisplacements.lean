/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointPolarKernels
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySectionHessian
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
import Mathlib.Algebra.MvPolynomial.Funext

/-! For the line-plus-isolated-points branch of the count with a base line and isolated points, a Hessian
of rank at most two costs five original displacements. At zero normal
shift the coefficient pencil alone contributes two additional conditions. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] {f n : ℕ}

theorem zeroNormalHessian (M : NormalForms k 4 f) (four : 4≤f)
    (shape : lineAndPoints M.base) (gen : M.genericallyFinite) (small : ∀ y≠0,affineDim (M.fiber y)≤1)
    (F : Poly k n) (hom : F.IsHomogeneous 3) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual) :
    codimAtLeast {h : Vec k n | (e h).2=0 ∧ (hessian F h).rank≤2} 6 := by
  let Q (c : Vec k f) := ∑ i,c i • M.outputs i
  have quad (c) : (Q c).IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ _ fun i _ ↦ by rw [smul_eq_C_mul]; exact (M.quadratic i).C_mul _
  let S := {c : Vec k f | (quadricHessian k 4 (Q c)).rank≤2}
  let T := {h : Vec k n | (e h).2=0 ∧ (hessian F h).rank≤2}
  let N := (LinearMap.snd k (Vec k f) (Vec k 4)).comp e.toLinearMap
  let C := (LinearMap.fst k (Vec k f) (Vec k 4)).comp e.toLinearMap
  let R := e.symm.toLinearMap.comp (LinearMap.inr k (Vec k f) (Vec k 4))
  let J := e.symm.toLinearMap.comp (LinearMap.inl k (Vec k f) (Vec k 4))
  have projects (h) (ht : h∈T) : C h∈S := by
    have polarEq : polar F h=linearPullback N (Q (C h)) := normalModel_freePolar M e.toLinearMap form h ht.1
    have recovers : linearPullback R (polar F h)=Q (C h) := by
      apply MvPolynomial.funext
      intro x
      rw [eval_linearPullback,polarEq,eval_linearPullback]
      change eval (e (e.symm (0,x))).2 _=_
      rw [e.apply_symm_apply]
    have rank := effective_pullback_le_effective R (polar F h)
    rw [recovers,←quadricHessian_rank_effective (quad _),←quadricHessian_rank_effective (cubicPolar_homogeneous hom h),
      show quadricHessian k n (polar F h)=hessian F h from cubicHessianMap_apply hom h] at rank
    exact rank.trans ht.2
  have dim := linearImage_dimension_le S T C J projects (fun h ht ↦ by
    change e.symm ((e h).1,0)=h
    rw [←show (e h).2=0 from ht.1,Prod.mk.eta,e.symm_apply_apply])
  have ambient := e.finrank_eq
  simp only [finrank_prod,finrank_fin_fun] at ambient
  have cut := pencilRankCodimension M four shape gen small 0 2
  have cod : codimAtLeast S 2 := by simpa only [add_zero] using cut
  rcases cod with empty | ⟨_,size⟩
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr (fun h hh ↦ Set.eq_empty_iff_forall_notMem.mp empty _ (projects h hh)))
  exact Or.inr ⟨by omega,dim.trans (size.trans_eq (by rw [show n-6=f-2 by omega]))⟩

/-- The codimension of rank at most two is at least five. At nonzero
normal shifts three conditions come from the normal Jacobian and two
from the coefficient of the quadratic restricted to its kernel. -/
theorem lowHessian (M : NormalForms k 4 f) (many : 4≤f)
    (shape : lineAndPoints M.base) (gen : M.genericallyFinite) (small : ∀ y≠0,affineDim (M.fiber y)≤1)
    (F : Poly k n) (hom : F.IsHomogeneous 3) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual) :
    codimAtLeast {h | (hessian F h).rank≤2} 5 := by
  let N := (LinearMap.snd k (Vec k f) (Vec k 4)).comp e.toLinearMap
  let B := (e.trans (LinearEquiv.prodComm k (Vec k f) (Vec k 4))).trans (splitEndpointCoordinates k 4 f).symm
  let T := {h : Vec k n | h∉N.ker ∧ (hessian F h).rank≤2}
  let Z := B.symm ⁻¹' T
  have read (z : Vec k (4+f)) : e (B.symm z)=(back (m:=4) z,front (n:=f) z) := e.apply_symm_apply _
  have low (z) (hz : z∈Z) : (jacobian M.outputs (front (n:=f) z)).rank≤1 := by
    have cross := normalModel_displacementCrossRank M F hom e form (B.symm z)
    rw [read] at cross
    have cap : (hessian F (B.symm z)).rank≤2 := hz.2
    change 2*(jacobian M.outputs (front (n:=f) z)).rank≤_ at cross
    omega
  let S := {p : Vec k 4 | (jacobian M.outputs p).rank≤1}
  have fibre (p : Vec k 4) : dimAtMost {c : Vec k f | Fin.append p c∈Z} ((f-2:ℕ):ℤ) := by
    by_cases hit : ∃ c : Vec k f,Fin.append p c∈Z
    · obtain ⟨c₀,member⟩ := hit
      have pp (c : Vec k f) : front (Fin.append p c)=p := funext (Fin.append_left p c)
      have cc (c : Vec k f) : back (Fin.append p c)=c := funext (Fin.append_right p c)
      have rank := pp c₀ ▸ low _ member
      apply dimAtMost_subset _ (coefficientDimension M shape small p rank
        (fun x ↦ eval x (polar M.residual p)))
      intro c inside
      let h := B.symm (Fin.append p c)
      have eh : e h=(c,p) := (read _).trans (Prod.ext (cc c) (pp c))
      have mem : h∈T := inside
      have nonzero : (e h).2≠0 := mem.1
      have J := nonzeroJacobian M shape gen small _ nonzero
      have vanish := normalModel_lowHessian_restriction M F hom e form h J mem.2
      rw [eh] at vanish
      exact fun x hx y hy ↦ (vanish x hx).trans (vanish y hy).symm
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr (fun c h ↦ hit ⟨c,h⟩))
  obtain ⟨_,ct⟩ := hessianRank_offSubspace_constructible F N.ker 2
  have dim := incidence_dimension_over_head Z (complexity_linearPullback B.symm.toLinearMap ct) S
    (jacobianDimension M shape gen small 1) low fibre
  have cod : codimAtLeast Z 5 := Or.inr ⟨by omega,by
    rw [show 4+f-5=1+(f-2) by omega]
    exact affineDim_le_of_dimAtMost dim⟩
  have pre := codimAtLeast_surjectivePreimage B.toLinearMap B.surjective cod
  have eq : B ⁻¹' Z=T := Set.ext fun h ↦ by change B.symm (B h)∈T ↔ h∈T;rw [B.symm_apply_apply]
  change codimAtLeast (B ⁻¹' Z) 5 at pre
  rw [eq] at pre
  have origin := zeroNormalHessian M many shape gen small F hom e form
  have both := codimAtLeast_union (codim_subset (Set.Subset.rfl) origin (by decide : 5≤6)) pre
  apply codim_subset _ both (le_refl 5)
  intro h hh
  by_cases atZero : (e h).2=0
  · exact Or.inl ⟨atZero,hh⟩
  · exact Or.inr ⟨atZero,hh⟩

/-- A Hessian of rank at most four costs at least two normal conditions. -/
theorem mediumHessian (M : NormalForms k 4 f)
    (shape : lineAndPoints M.base) (gen : M.genericallyFinite) (small : ∀ y≠0,affineDim (M.fiber y)≤1)
    (F : Poly k n) (hom : F.IsHomogeneous 3) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual) :
    codimAtLeast {h | (hessian F h).rank≤4} 2 := by
  let N := (LinearMap.snd k (Vec k f) (Vec k 4)).comp e.toLinearMap
  have onto : Function.Surjective N := fun p ↦ ⟨e.symm (0,p),congrArg Prod.snd (e.apply_symm_apply _)⟩
  let S := {p : Vec k 4 | (jacobian M.outputs p).rank≤2}
  have dim : codimAtLeast S 2 := Or.inr ⟨by decide,affineDim_le_of_dimAtMost
    (jacobianDimension M shape gen small 2)⟩
  apply codim_subset _ (codimAtLeast_surjectivePreimage N onto dim) (le_refl 2)
  intro h low
  have cross := normalModel_displacementCrossRank M F hom e form h
  change (jacobian M.outputs (e h).2).rank≤2
  change (hessian F h).rank≤4 at low
  omega

end DimensionGrowth.LinePoint
