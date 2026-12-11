/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryActiveGradientPairs
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseOppositeRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeHessianPairs
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSingular
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! Opposite-scalar bounds on the original twenty parameters for both nonzero residual models in
the endpoint incidence estimates for quadratic outputs. The rank-zero point is isolated. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- In an active model the entire vector singular locus has zero normal
coordinate. This holds for every coordinate frame of the model. -/
theorem activeSquare_singularNormal [Infinite k] [NeZero (2:k)] [NeZero (3:k)]
    {F : Poly k 10} (hom : F.IsHomogeneous 3) (c : k) (l : Vec k 3) (active : c≠0 ∨ l≠0)
    (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4))
    (form : ∀ h,eval h F=dot (e h).1 ((activeSquareNormal c l).mapValue (e h).2)+
      eval (e h).2 (activeSquareNormal c l).residual)
    (h : Vec k 10) (zero : gradientAt F h=0) : (e h).2=0 := by
  let M := activeSquareNormal c l
  have atZero : gradientAt F (0 : Vec k 10)=0 := by simpa using cubicGradient_smul hom (0:k) (0 : Vec k 10)
  have grad := M.splitGradient_eq e form 0 h (atZero.trans zero.symm)
  rw [e.map_zero] at grad
  obtain ⟨yz,pow⟩ := activeSquare_axisPair c l active 0 (e h).2 0 (e h).1 rfl grad.1 grad.2
  funext i
  cases i using Fin.cases with
  | zero => exact eq_zero_of_pow_eq_zero (by simpa only [Pi.zero_apply,zero_pow (by decide : 2≠0)] using pow.symm : ((e h).2 0)^2=0)
  | succ j => exact congrFun yz j

/-- Both active residuals use all ten effective variables. -/
theorem activeSquare_effective [Infinite k] [NeZero (2:k)] [NeZero (3:k)]
    {F : Poly k 10} (hom : F.IsHomogeneous 3) (c : k) (l : Vec k 3) (active : c≠0 ∨ l≠0)
    (model : (activeSquareNormal c l).hasModel F) : effective F=10 := by
  let M := activeSquareNormal c l
  obtain ⟨L,onto,form⟩ := model
  have dims : finrank k (Vec k 10)=finrank k (Vec k 6 × Vec k 4) := by simp [finrank_prod]
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  have vertices : vertex F={0} := by
    apply M.vertex_eq_zero_of_normal L onto form e.injective
    intro h hv
    have member : h∈(cubicHessianMap F).ker := (cubicHessianMap_ker hom).symm ▸ hv
    have matrix : hessian F h=0 := (cubicHessianMap_apply hom h).symm.trans member
    have eq := cubicHessian_mul_self hom h
    rw [matrix,zero_mulVec] at eq
    exact activeSquare_singularNormal hom c l active e form h ((smul_eq_zero.mp eq.symm).resolve_left (NeZero.ne _))
  obtain ⟨same,total⟩ := vertex_kernel_rank F
  have trivial : (Fintype.linearCombination k (fun i ↦ pderiv i F)).ker=⊥ :=
    SetLike.coe_injective (same.symm.trans vertices)
  rwa [trivial,finrank_bot,add_zero] at total

/-- In particular ranks one and two cost at least six and five
displacement conditions, respectively. -/
theorem activeSquare_hessianCodim [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    {F : Poly k 10} (hom : F.IsHomogeneous 3) (c : k) (l : Vec k 3) (active : c≠0 ∨ l≠0)
    (model : (activeSquareNormal c l).hasModel F) (r : ℕ) :
    codimAtLeast {h | h∉(⊥ : Submodule k (Vec k 10)) ∧ (hessian F h).rank=r} (7-r) := by
  let M := activeSquareNormal c l
  have pairs := M.hessianPairs_dimension_of_gradientPairs model hom (activeSquare_gradientPairs_dimension c l active)
  have dims := hessianRankLocus_of_pairs (e:=3) (affineDim_le_of_dimAtMost pairs) r
  let S := {h | h∉(⊥ : Submodule k (Vec k 10)) ∧ (hessian F h).rank=r}
  refine Or.inr ⟨by omega,?_⟩
  by_cases high : 7≤r
  · rw [Nat.sub_eq_zero_of_le high,Nat.sub_zero]
    exact (affineDim_mono (Set.subset_univ S)).trans_eq (affineDim_univ _)
  rw [show 10-(7-r)=3+r by omega]
  have sub : S⊆{h | (hessian F h).rank≤r} := fun _ hz ↦ hz.2.le
  exact (affineDim_mono sub).trans (affineDim_le_of_dimAtMost dims)

/-- A geometric active presentation suffices for the actual
residue-field character sum; the displacement and frequency stay in
their original ten coordinates. -/
theorem activeSquare_oppositeFixedRows (gauss : Claim.quadraticAndScalarSums) :
    ∃ b : ℕ, (oppositeRankTable 10 (fun r ↦ 7-r)).length≤b ∧
      ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (F : Poly k 10) (ψ : AddChar k ℂ),
      F.IsHomogeneous 3 → (∃ (c : Alg k) (l : Vec (Alg k) 3), (c≠0 ∨ l≠0) ∧
        (activeSquareNormal c l).hasModel (geometric F)) → ψ≠1 → ringChar k≠2 →
      rows (fun z : Vec k (10+10) ↦ if front z=0 then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
          (oppositeRankTable 10 (fun r ↦ 7-r)) b 2 := by
  obtain ⟨b,len,apply⟩ := oppositeCubic_rankRows gauss 10 (fun r ↦ 7-r) (fun _ _ ↦ by omega)
  refine ⟨b,len,?_⟩
  rintro k _ _ _ _ F ψ hom ⟨c,l,active,model⟩ nt odd
  let φ := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (3:k))⟩
  have geo := hom.map φ
  have eff := (effective_baseChange (E:=Alg k) F).symm.trans (activeSquare_effective geo c l active model)
  have origin (h : Vec k 10) : geomGrid (⊥ : Submodule (Alg k) (Vec (Alg k) 10)) h ↔ h=0 := by
    change extendVec φ h=0 ↔ _
    exact ⟨fun eq ↦ funext fun i ↦ φ.injective ((congrFun eq i).trans φ.map_zero.symm),fun eq ↦ by ext;simp [eq,extendVec]⟩
  simpa only [origin] using apply k F ψ ⊥ hom eff nt odd (activeSquare_hessianCodim geo c l active model)

end DimensionGrowth
