/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineShiftRanks
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineNonsingularMember
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.GenericallyFiniteNormalVertex
import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanWeilBound
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows

/-! In the single-base-line family the unmasked opposite-scalar sum
has a uniform fifth-scale rank table on the original finite field. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] {f n : ℕ}

/-- The codimension of rank at most two is at least five. At nonzero
normal shifts three conditions come from the normal Jacobian and two
from the coefficient of the quadratic restricted to its kernel. -/
theorem singleLine_lowHessian_codim (M : NormalForms k 4 f) (many : 2≤f)
    (line : singleLine M.base) (gen : M.genericallyFinite) (small : ∀ y≠0,affineDim (M.fiber y)≤1)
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
      have base : M.mapValue p=0 := by
        by_contra off
        have two := M.singleLine_offBase_jacobianRank line small p off
        omega
      apply dimAtMost_subset _ (singleLine_lowJacobian_coefficientDimension M line small p base rank
        (fun x ↦ eval x (polar M.residual p)))
      intro c inside
      let h := B.symm (Fin.append p c)
      have eh : e h=(c,p) := (read _).trans (Prod.ext (cc c) (pp c))
      have mem : h∈T := inside
      have nonzero : (e h).2≠0 := mem.1
      have J := M.singleLine_jacobian_ne_zero line gen small _ nonzero
      have vanish := normalModel_lowHessian_restriction M F hom e form h J mem.2
      rw [eh] at vanish
      exact fun x hx y hy ↦ (vanish x hx).trans (vanish y hy).symm
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr (fun c h ↦ hit ⟨c,h⟩))
  obtain ⟨_,ct⟩ := hessianRank_offSubspace_constructible F N.ker 2
  have dim := incidence_dimension_over_head Z (complexity_linearPullback B.symm.toLinearMap ct) S
    (M.singleLine_jacobianRank_dimension line gen small 1) low fibre
  have cod : codimAtLeast Z 5 := Or.inr ⟨by omega,by
    rw [show 4+f-5=1+(f-2) by omega]
    exact affineDim_le_of_dimAtMost dim⟩
  have pre := codimAtLeast_surjectivePreimage B.toLinearMap B.surjective cod
  have eq : B ⁻¹' Z=T := Set.ext fun h ↦ by change B.symm (B h)∈T ↔ h∈T;rw [B.symm_apply_apply]
  change codimAtLeast (B ⁻¹' Z) 5 at pre
  rw [eq] at pre
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f≠0)
  have both := codimAtLeast_union (singleLine_zeroNormalRank_codim M line gen small F hom e form) pre
  apply codim_subset _ both (le_refl 5)
  intro h hh
  by_cases atZero : (e h).2=0
  · exact Or.inl ⟨atZero,hh.trans (by decide)⟩
  · exact Or.inr ⟨atZero,hh⟩

/-- A Hessian of rank at most four costs at least two normal conditions. -/
theorem singleLine_mediumHessian_codim (M : NormalForms k 4 f)
    (line : singleLine M.base) (gen : M.genericallyFinite) (small : ∀ y≠0,affineDim (M.fiber y)≤1)
    (F : Poly k n) (hom : F.IsHomogeneous 3) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual) :
    codimAtLeast {h | (hessian F h).rank≤4} 2 := by
  let N := (LinearMap.snd k (Vec k f) (Vec k 4)).comp e.toLinearMap
  have onto : Function.Surjective N := fun p ↦ ⟨e.symm (0,p),congrArg Prod.snd (e.apply_symm_apply _)⟩
  let S := {p : Vec k 4 | (jacobian M.outputs p).rank≤2}
  have dim : codimAtLeast S 2 := Or.inr ⟨by decide,affineDim_le_of_dimAtMost
    (M.singleLine_jacobianRank_dimension line gen small 2)⟩
  apply codim_subset _ (codimAtLeast_surjectivePreimage N onto dim) (le_refl 2)
  intro h low
  have cross := normalModel_displacementCrossRank M F hom e form h
  change (jacobian M.outputs (e h).2).rank≤2
  change (hessian F h).rank≤4 at low
  omega

/-- Rank zero never occurs at a nonzero displacement of the effective
cubic, so its unused table entry can have cost zero. -/
@[expose] def singleLineOppositeCost (r : ℕ) : ℕ :=
  if r=0 then 0 else if Even r then 9-2*r else 7-2*r

private theorem singleLine_costs (M : NormalForms k 4 f) (many : 2≤f)
    (line : singleLine M.base) (gen : M.genericallyFinite) (small : ∀ y≠0,affineDim (M.fiber y)≤1)
    (F : Poly k n) (hom : F.IsHomogeneous 3) (e : Vec k n ≃ₗ[k] (Vec k f × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual) (r : ℕ) :
    codimAtLeast {h | h∉(⊥ : Submodule k (Vec k n)) ∧ (hessian F h).rank=r} (singleLineOppositeCost r) := by
  by_cases lo : r≤2
  · refine codim_subset ?_ (singleLine_lowHessian_codim M many line gen small F hom e form) ?_
    · exact fun h hh ↦ (show (hessian F h).rank=r from hh.2).trans_le lo
    · interval_cases r <;> decide
  by_cases med : r≤4
  · refine codim_subset ?_ (singleLine_mediumHessian_codim M line gen small F hom e form) ?_
    · exact fun h hh ↦ (show (hessian F h).rank=r from hh.2).trans_le med
    · have lower : 3≤r := by omega
      interval_cases r <;> decide
  have cost : singleLineOppositeCost r=0 := by unfold singleLineOppositeCost; split <;> (try split) <;> omega
  rw [cost]
  exact Or.inr ⟨Nat.zero_le _,by simpa using (affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ n)⟩

/-- The same row table works for all geometric single-line presentations
and all nontrivial additive characters on the actual field of summation.
The original residual cubic is unrestricted. -/
theorem singleLine_oppositeFixedRows (f : ℕ) (many : 4≤f) :
    let n := f+4
    ∃ b : ℕ,(oppositeRankTable n singleLineOppositeCost).length≤b ∧
      ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (F : Poly k n)
        (ψ : AddChar k ℂ), F.IsHomogeneous 3 →
        geomNormal F 4 f (fun M ↦ singleLine M.base ∧ M.genericallyFinite ∧ ∀ y≠0,affineDim (M.fiber y)≤1) →
        ψ≠1 → ringChar k≠2 → rows (fun z : Vec k (n+n) ↦ if front z=0 then 0 else
          scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
          (oppositeRankTable n singleLineOppositeCost) b 2 := by
  intro n
  have cap (m : ℕ) (_ : m≤n) : singleLineOppositeCost m≤n := by
    dsimp [singleLineOppositeCost,n]
    split <;> (try split) <;> omega
  obtain ⟨b,len,rows⟩ := oppositeCubic_rankRows quadraticAndScalarSums_proved n _ cap
  refine ⟨b,len,?_⟩
  intro k _ _ _ _ F ψ hom ⟨M,model,line,gen,small⟩ nt odd
  let K := Alg k
  let φ := algebraMap k K
  let : NeZero (2:K) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))⟩
  have geo := hom.map φ
  have eff := (effective_baseChange (E:=K) F).symm.trans (M.genericallyFinite_effective model gen geo)
  obtain ⟨L,sur,formula⟩ := model
  have same : finrank K (Vec K n)=finrank K (Vec K f × Vec K 4) := by simp [n,finrank_prod]
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank same).mpr sur,sur⟩
  have origin (h : Vec k n) : geomGrid (⊥ : Submodule K (Vec K n)) h ↔ h=0 := by
    change extendVec φ h=0 ↔ _
    exact ⟨fun eq ↦ funext fun i ↦ φ.injective ((congrFun eq i).trans φ.map_zero.symm),fun eq ↦ by ext;simp [eq,extendVec]⟩
  simpa only [origin] using rows k F ψ ⊥ hom eff nt odd
    (singleLine_costs M (by omega) line gen small (geometric F) geo e formula)

/-- All unmasked opposite terms on nonzero shifts meet the scalar
budget of `Claim.singleLineSmallFibers`, also for four outputs in eight effective variables. -/
theorem singleLine_oppositeRows (f : ℕ) (many : 4≤f) :
    let n := f+4
    ∃ b : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k n) (ψ : AddChar k ℂ), F.IsHomogeneous 3 →
      geomNormal F 4 f (fun M ↦ singleLine M.base ∧ M.genericallyFinite ∧ ∀ y≠0,affineDim (M.fiber y)≤1) →
      ψ≠1 → ringChar k≠2 → fitsFifth (fun z : Vec k (n+n) ↦ if front z=0 then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) 2 b := by
  intro n
  obtain ⟨b,length,rows⟩ := singleLine_oppositeFixedRows f many
  refine ⟨b,fun k _ _ _ _ F ψ hom model nt odd ↦ ⟨_,length,?_,rows k F ψ hom model nt odd⟩⟩
  intro a ha
  rcases oppositeRankTable_mem ha with rfl | ⟨m,full,pos,le,par,rfl⟩
  · simp only [Nat.cast_zero,mul_zero,sub_zero]
    have lower : 8≤n := by dsimp [n];omega
    have := (show (8:ℝ)≤n by exact_mod_cast lower)
    linarith
  · simpa only [oppositeRow,costRow,displacementCost,singleLineOppositeCost,ite_eq_right pos.ne'] using oppositeRow_budget le full par

end DimensionGrowth
