/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicIncidenceChart
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicIncidenceFibres
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests

/-! The ground-field right inverse on the tangential image gives a
polynomial chart whose two active functionals persist after base change. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.QuadricConicFlatData
variable {k : Type} [Field k] {M : Mat k 6} {B : Fin 6 → Poly k 3}

def slopeMap (V : QuadricConicFrame M B) : Vec k 9 →ₗ[k] Vec k 3 :=
  V.coordinates.symm.toLinearMap.comp (flagTailLift.comp ((LinearMap.funLeft k k (Fin.succ : Fin 2 → Fin 3)).comp
    (V.coordinates.toLinearMap.comp (LinearMap.funLeft k k (Fin.natAdd 6 : Fin 3 → Fin 9)))))

def ofFrame (F : Poly k 9) (V : QuadricConicFrame M B) (c : Poly k 3) (J : Vec k 6 →ₗ[k] Vec k 6) :
    QuadricConicFlatData k where
  slope := (slopeMap V).toMatrix'
  gradient i := pderiv i F
  outputs := B
  projection := M*J.toMatrix'
  tangent := M
  mixedLift := J.toMatrix'*(Matrix.of fun i ↦ (quadricHessian k 3 (B i))*ᵥV.axis)
  axisLift := J (quadricZeroCentreOutputs B V.axis)
  axis := V.axis
  linear := polar c V.axis
  quadratic := gradientAt c V.axis

theorem ofFrame_fibres {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] (ι : k →+* K)
    (F : Poly k 9) (hom : F.IsHomogeneous 3) (sym : M.IsSymm) (rk : M.rank=3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (V : QuadricConicFrame M B) (c : Poly k 3) (ch : c.IsHomogeneous 3)
    (J : Vec k 6 →ₗ[k] Vec k 6) (lift : M*ᵥJ (quadricZeroCentreOutputs B V.axis)≠0) :
    let D := ofFrame F V c J
    complexity (D.incidence ι) 32 ∧ ∀ s h a,dimAtMost {w : Vec K 9 | Fin.append s (Fin.append (Fin.append h a) w)∈D.incidence ι} 4 := by
  intro D
  have bound := D.incidence_complexity ι (fun i ↦ (show (pderiv i F).IsHomogeneous 2 from hom.pderiv).totalDegree_le)
    (fun i ↦ (bh i).totalDegree_le) (cubicPolar_homogeneous ch V.axis).totalDegree_le
  refine ⟨bound,D.incidence_fibres ι (M.map ι).mulVecLin.range ?_ ?_ ?_ ?_ bound⟩
  · rw [finrank_range_mulVecLin]
    have test (r : ℕ) : r≤(M.map ι).rank ↔ r≤M.rank := by
      rw [flagFrame_rank_iff_minor,flagFrame_rank_iff_minor]
      have det (p q : Fin r ↪ Fin 6) : ((M.map ι).submatrix p q).det=ι ((M.submatrix p q).det) := (ι.map_det _).symm
      simp only [det,map_ne_zero]
    exact (le_antisymm ((test _).mp le_rfl) ((test _).mpr le_rfl)).trans rk
  · intro x hx
    refine ⟨(J.toMatrix'.map ι)*ᵥx,?_⟩
    change (M.map ι)*ᵥ((J.toMatrix'.map ι)*ᵥx)=x
    rw [mulVec_mulVec,← Matrix.map_mul]
    exact hx
  · by_contra! none
    apply lift
    funext i
    let e : Vec K 6 := Pi.single i 1
    have h := none ((M.map ι)*ᵥe) ⟨e,rfl⟩
    change (ι ∘ D.axisLift) ⬝ᵥ (M.map ι)*ᵥe=0 at h
    rw [(sym.map ι).dotProduct_mulVec_comm,single_dotProduct,one_mul,← RingHom.map_mulVec] at h
    exact ι.injective (h.trans (map_zero ι).symm)
  · intro zero
    have ground : V.axis=0 := funext fun i ↦ ι.injective ((congrFun zero i).trans (map_zero ι).symm)
    have eq := congrArg (fun x ↦ V.coordinates x 0) ground
    simp [QuadricConicFrame.axis] at eq

end DimensionGrowth.QuadricConicFlatData
