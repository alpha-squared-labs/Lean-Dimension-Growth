/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseActiveRadicalPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineOppositeRows
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! The full opposite-scalar table over the original field for an active
residual, with all degrees of the small image allowed. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.NormalForms
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] {f : ℕ}

theorem finiteBase_activeRadical_polarCosts (M : NormalForms k 4 f) (finite : M.base.Finite) (four : 4≤f)
    (active : M.activeOnNormalRadical) {F : Poly k (f+4)} (model : M.hasModel F)
    (hom : F.IsHomogeneous 3) (r : ℕ) :
    codimAtLeast {h | h∉(⊥ : Submodule k (Vec k (f+4))) ∧ (hessian F h).rank=r} (singleLineOppositeCost r) := by
  by_cases small : r=2
  · subst r
    obtain ⟨L,sur,form⟩ := model
    have dims : finrank k (Vec k (f+4))=finrank k (Vec k f × Vec k 4) := by simp [finrank_prod]
    let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr sur,sur⟩
    have base := codimAtLeast_union (M.finiteBase_zeroNormal_lowHessian finite four F hom e form)
      (M.finiteBase_nonradical_lowHessian finite four F hom e form)
    have cap := codimAtLeast_union base (M.finiteBase_activeRadical_lowHessian finite four active F hom e form)
    apply codim_subset _ cap (by decide)
    rintro h ⟨_,two⟩
    by_cases zero : (e h).2=0
    · exact Or.inl (Or.inl ⟨zero,two.le⟩)
    by_cases dead : jacobian M.outputs (e h).2=0
    · exact Or.inr ⟨zero,by rw [dead,rank_zero],two.le⟩
    exact Or.inl (Or.inr ⟨dead,two.le⟩)
  refine codim_subset ?_ (M.finiteBase_hessianRank_addTwo four model hom finite r) ?_
  · intro h hh
    exact (show (hessian F h).rank=r from hh.2).le
  by_cases hi : 5≤r
  · unfold singleLineOppositeCost
    split <;> (try split) <;> omega
  have rlo : r≤4 := by omega
  interval_cases r <;> first | contradiction | decide

/-- Original-residue opposite rows for every image degree and every
active common radical, including the zero radical. -/
theorem finiteBase_activeRadical_oppositeRows (gauss : Claim.quadraticAndScalarSums) (f : ℕ) (four : 4≤f) :
    let n := f+4
    ∃ b : ℕ,(oppositeRankTable n singleLineOppositeCost).length≤b ∧
      ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (F : Poly k n) (ψ : AddChar k ℂ),
        F.IsHomogeneous 3 → geomNormal F 4 f (fun M ↦ M.base.Finite ∧ M.activeOnNormalRadical) →
        ψ≠1 → ringChar k≠2 → rows (fun z : Vec k (n+n) ↦ if front z=0 then 0 else
          scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) (oppositeRankTable n singleLineOppositeCost) b 2 := by
  intro n
  obtain ⟨b,len,use⟩ := oppositeCubic_rankRows gauss n singleLineOppositeCost (by
    intro r _
    unfold singleLineOppositeCost n
    split <;> (try split) <;> omega)
  refine ⟨b,len,?_⟩
  rintro k _ _ _ _ F ψ hom ⟨M,model,finite,radical⟩ nt odd
  let φ := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))⟩
  have geo := hom.map φ
  have eff := (effective_baseChange (E:=Alg k) F).symm.trans (M.activeNormalRadical_effective radical model geo)
  have origin (h : Vec k n) : geomGrid (⊥ : Submodule (Alg k) (Vec (Alg k) n)) h ↔ h=0 := by
    change extendVec φ h=0 ↔ _
    exact ⟨fun eq ↦ funext fun i ↦ φ.injective ((congrFun eq i).trans φ.map_zero.symm),fun eq ↦ by ext;simp [eq,extendVec]⟩
  simpa only [origin] using use k F ψ ⊥ hom eff nt odd (M.finiteBase_activeRadical_polarCosts finite four radical model geo)

end DimensionGrowth.NormalForms
