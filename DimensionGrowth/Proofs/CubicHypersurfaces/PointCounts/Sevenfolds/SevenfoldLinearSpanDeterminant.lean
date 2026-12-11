/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldConeSingularLifts
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

/-! Completion of the linear singular four-space case of the cubic sevenfold classification.
The singular quadric-cone image gives six affine dimensions of singular
points in the original nine variables and is therefore impossible. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

/-- The one adjustable free coefficient costs at most one dimension
on the seven-dimensional inverse image of the base plane. -/
theorem binaryVeronese_singularDimension {F : Poly k 9} (hom : F.IsHomogeneous 3)
    (on : ∀ x,eval x F=0 → (hessian F x).rank≤6) (M : NormalForms k 4 4)
    (model : M.hasModel F) (D : BinaryVeroneseFrame M) : 6≤affineDim (singularCone F) := by
  obtain ⟨L,onto,values⟩ := model
  change ∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual at values
  let T := D.B.mulVecLin.comp ((LinearMap.snd k (Vec k 4) (Vec k 4)).comp L)
  have size := T.finrank_range_add_finrank_ker
  have small := Submodule.finrank_le T.range
  rw [finrank_fin_fun] at size small
  have high : 7≤finrank k T.ker := by omega
  obtain ⟨h,lift⟩ := onto ((Pi.single 2 1 : Vec k 4),0)
  let Z := singularCone F
  let out (i : Fin 9) : Poly k (9+1) := X (i.castAdd 1)-X ((0:Fin 1).natAdd 9)*C (h i)
  have cover : (T.ker : Set _)⊆parametrizedImage Z out := by
    intro x hx
    obtain ⟨c,root⟩ := D.singularLift hom on L onto values h lift x hx
    refine ⟨x+c • h,root,fun _ ↦ c,funext fun i ↦ ?_⟩
    simp only [out,map_sub,map_mul,eval_X,eval_C,Fin.append_left,Fin.append_right,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have le := (affineDim_mono cover).trans (parametrizedImage_dimension Z out)
  rw [subspace_affineDim] at le
  have seven : (7 : WithBot ℕ∞)≤(finrank k T.ker : WithBot ℕ∞) := by exact_mod_cast high
  have bound := seven.trans le
  change (7 : WithBot ℕ∞)≤affineDim (singularCone F)+1 at bound
  generalize value : affineDim (singularCone F)=s at bound ⊢
  cases s with
  | bot => norm_num at bound
  | coe d =>
    induction d using ENat.recTopCoe with
    | top => norm_num
    | coe e =>
      have b : 7≤e+1 := ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp bound)
      exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (show 6≤e by omega))

/-- For any characteristic-zero ground field a geometrically integral
cubic sevenfold with at least eight effective variables, small Gauss
image, five-dimensional affine singular cone and a maximal component
spanning a four-space is geometrically a rank-one determinant section. -/
theorem sevenfold_linearSpan_determinant {K : Type} [Field K] [CharZero K] {F : Poly K 9}
    (geo : geoForm 3 F) (large : 8≤effective F) (image : affineDim (gaussCone (geometric F))≤5)
    (sing : affineDim (singularCone (geometric F))=5) (span : spanCase F 4) :
    determinantSection (geometric F) 1 := by
  rcases sevenfold_linearSpan_coneReduction geo large image sing span with solved |
    ⟨M,model,ess,inf,r,a,b,nr,ha,hb,q₀,q₁,q₃⟩
  · exact solved
  obtain ⟨B,rank,fst,mid,last,_,base⟩ := quaternaryNormal_coneBaseLine M inf r nr ha hb q₀ q₁ q₃
  let D : BinaryVeroneseFrame M := ⟨r,nr,B,rank,fst,mid,last,base,ess⟩
  have hom : (geometric F).IsHomogeneous 3 := geo.1.map _
  have on := cubicGaussImage_hessianRank hom geo.2 (dimAtMost_of_affineDim_le _ (d:=5) image)
  have low := binaryVeronese_singularDimension hom on M model D
  rw [sing] at low
  norm_num at low

end DimensionGrowth
