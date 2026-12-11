/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineQuotientFibres
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSingular
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows
import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanWeilBound
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! The unmasked opposite-scalar estimate for the positive-dimensional
base branch of `Claim.descendedSingularPlane`. Only the presentation over the algebraic closure is
used; the exponential sum and both Fourier variables stay in the
original residue field. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem baseLineQuotient_effective [Infinite k] [NeZero (2:k)] (M : NormalForms k 4 6)
    (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (output : ∀ t,M.mapValue t=A (baseLineQuadraticValue t)) (F : Poly k 10) (hom : F.IsHomogeneous 3)
    (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual) : effective F=10 := by
  have vertexEq : vertex F={0} := by
    apply M.vertex_eq_zero_of_normal e.toLinearMap e.surjective form e.injective
    intro h hv
    have member : h∈(cubicHessianMap F).ker := (cubicHessianMap_ker hom).symm ▸ hv
    have zero : hessian F h=0 := (cubicHessianMap_apply hom h).symm.trans member
    by_contra nz
    apply baseLineQuotient_jacobian_nonzero M A one output (e h).2 nz
    apply Matrix.ext
    intro i j
    have col := normalModel_freeHessianColumn M F hom e form h i (e.symm (0,Pi.single j 1))
    rw [zero,zero_mulVec,dotProduct_zero,e.apply_symm_apply,mulVec_single_one] at col
    exact col.symm
  obtain ⟨same,total⟩ := vertex_kernel_rank F
  have trivial : (Fintype.linearCombination k (fun i ↦ pderiv i F)).ker=⊥ :=
    SetLike.coe_injective (same.symm.trans vertexEq)
  rwa [trivial,finrank_bot,add_zero] at total

/-- Ranks three and four already force the two transverse displacement
coordinates to vanish. -/
theorem baseLineQuotient_mediumHessian_codim [IsAlgClosed k] [NeZero (2:k)] (M : NormalForms k 4 6)
    (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (output : ∀ t,M.mapValue t=A (baseLineQuadraticValue t)) (F : Poly k 10) (hom : F.IsHomogeneous 3)
    (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual) :
    codimAtLeast {h : Vec k 10 | (hessian F h).rank≤4} 2 := by
  let N := (LinearMap.snd k (Vec k 6) (Vec k 4)).comp e.toLinearMap
  let L := (LinearMap.funLeft k k (Fin.castAdd 2 : Fin 2 → Fin 4)).comp N
  have onto : Function.Surjective L := by
    intro u
    refine ⟨e.symm (0,Fin.append u (0 : Vec k 2)),?_⟩
    change front (m:=2) (n:=2) (e (e.symm (0,Fin.append u (0 : Vec k 2)))).2=u
    rw [e.apply_symm_apply]
    exact funext (Fin.append_left u _)
  have ker := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at ker
  have incl : {h : Vec k 10 | (hessian F h).rank≤4}⊆(L.ker : Set (Vec k 10)) := by
    intro h low
    have cross := normalModel_displacementCrossRank M F hom e form h
    have no : ¬ ((e h).2 0≠0 ∨ (e h).2 1≠0) := by
      intro off
      have bound := baseLineQuotient_jacobian_offPlane M A one output _ off
      change (hessian F h).rank≤4 at low
      omega
    push Not at no
    change L h=0
    funext i;fin_cases i
    · exact no.1
    · exact no.2
  have dim := (affineDim_mono incl).trans_eq (subspace_affineDim L.ker)
  exact Or.inr ⟨by decide,dim.trans (by exact_mod_cast (show finrank k L.ker≤8 by omega))⟩

private theorem baseLineQuotient_oppositeCosts [IsAlgClosed k] [NeZero (2:k)] (M : NormalForms k 4 6)
    (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (output : ∀ t,M.mapValue t=A (baseLineQuadraticValue t)) (F : Poly k 10) (hom : F.IsHomogeneous 3)
    (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 (M.mapValue (e h).2)+eval (e h).2 M.residual) (r : ℕ) :
    codimAtLeast {h | h∉(⊥ : Submodule k (Vec k 10)) ∧ (hessian F h).rank=r} (if Even r then 9-2*r else 7-2*r) := by
  by_cases zero : r=0
  · subst r
    left
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro h ⟨nz,eq⟩
    exact (Nat.ne_of_gt (positive_hessianRank_of_effective hom (baseLineQuotient_effective M A one output F hom e form) nz)) eq
  by_cases small : r≤2
  · refine codim_subset (V:={h | (hessian F h).rank≤2}) ?_
      (baseLineQuotient_lowHessian_codim M A one output F hom e form) ?_
    · rintro h ⟨_,eq⟩
      exact eq.trans_le small
    · interval_cases r <;> first | contradiction | decide
  by_cases mid : r≤4
  · refine codim_subset (V:={h | (hessian F h).rank≤4}) ?_
      (baseLineQuotient_mediumHessian_codim M A one output F hom e form) ?_
    · rintro h ⟨_,eq⟩
      exact eq.trans_le mid
    · have three : 3≤r := by omega
      interval_cases r <;> decide
  have none : (if Even r then 9-2*r else 7-2*r)=0 := by split <;> omega
  rw [none]
  exact Or.inr ⟨by decide,by simpa using (affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ 10)⟩

def baseLineOppositeCost (r : ℕ) : ℕ := if Even r then 9-2*r else 7-2*r

theorem baseLineOpposite_fifth : ∀ a∈oppositeRankTable 10 baseLineOppositeCost,6*a.1-a.2≤34 := by
  intro a mem
  rcases oppositeRankTable_mem mem with rfl | ⟨m,f,pos,le,par,rfl⟩
  · norm_num
  · exact (oppositeRow_budget le f par).trans_eq (by norm_num)

/-- The opposite table is fixed before the field, cubic and character. -/
theorem sixQuaternary_baseLine_oppositeFixedRows :
    ∃ b : ℕ,(oppositeRankTable 10 baseLineOppositeCost).length≤b ∧
      ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 10) (ψ : AddChar k ℂ), F.IsHomogeneous 3 →
      geomNormal F 4 6 (fun M ↦ M.base.Infinite) → ψ≠1 → ringChar k≠2 →
      rows (fun s : Vec k (10+10) ↦ if front s=0 then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front s) (back s))
        (oppositeRankTable 10 baseLineOppositeCost) b 2 := by
  obtain ⟨b,len,rows⟩ := oppositeCubic_rankRows quadraticAndScalarSums_proved 10 baseLineOppositeCost
    (fun r _ ↦ by unfold baseLineOppositeCost;split <;> omega)
  refine ⟨b,len,?_⟩
  intro k _ _ _ _ F ψ hom ⟨M,⟨L,onto,values⟩,inf⟩ nt odd
  let K := Alg k
  let φ := algebraMap k K
  let G := geometric F
  let : NeZero (2:K) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))⟩
  obtain ⟨T,A,N,one,output,vals,residual⟩ := sixQuaternary_infiniteBase_adapted M inf
  have same : finrank K (Vec K 10)=finrank K (Vec K 6 × Vec K 4) := by simp [finrank_prod]
  let E := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank same).mpr onto,onto⟩
  let e := E.trans ((LinearEquiv.refl K (Vec K 6)).prodCongr T.symm)
  have swap (h : Vec K 10) : e h=((L h).1,T.symm (L h).2) := rfl
  have form (h : Vec K 10) : eval h G=dot (e h).1 (N.mapValue (e h).2)+eval (e h).2 N.residual := by
    rw [values,swap,vals,residual,T.apply_symm_apply]
  have eff := (effective_baseChange (E:=K) F).symm.trans (baseLineQuotient_effective N A one output G (hom.map φ) e form)
  have origin (h : Vec k 10) : geomGrid (⊥ : Submodule K (Vec K 10)) h ↔ h=0 := by
    change extendVec φ h=0 ↔ _
    exact ⟨fun eq ↦ funext fun i ↦ φ.injective ((congrFun eq i).trans φ.map_zero.symm),fun eq ↦ by ext;simp [eq,extendVec]⟩
  simpa only [origin] using rows k F ψ ⊥ hom eff nt odd (baseLineQuotient_oppositeCosts N A one output G (hom.map φ) e form)

/-- The unmasked opposite-scalar term on every nonzero original
displacement in `Claim.descendedSingularPlane` with infinite geometric projective base has fifth-
scale rows, with amplitude constant 2 and uniform constructible complexity. -/
theorem sixQuaternary_baseLine_oppositeRows :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 10) (ψ : AddChar k ℂ), F.IsHomogeneous 3 →
      geomNormal F 4 6 (fun M ↦ M.base.Infinite) → ψ≠1 → ringChar k≠2 →
      fitsFifth (fun s : Vec k (10+10) ↦ if front s=0 then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front s) (back s)) 2 b := by
  obtain ⟨b,len,bound⟩ := sixQuaternary_baseLine_oppositeFixedRows
  refine ⟨b,fun k _ _ _ _ F ψ hom model nt odd ↦ ⟨_,len,?_,bound k F ψ hom model nt odd⟩⟩
  intro a ha
  exact (baseLineOpposite_fifth a ha).trans_eq (by norm_num)

end DimensionGrowth
