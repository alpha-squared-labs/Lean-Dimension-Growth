/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.RestrictedHessianRankExtension
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ConjugateRadicalIntersectionFlag
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineSquareRadicalHessian
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularTopQuadrics
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoPencilModel
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent

/-! For a ground pencil above a conjugate pair, extending the marked span
by one tangent coordinate can increase its transverse rank by at most two. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem quadraticRestriction_hyperplaneRank {k : Type} [Field k] {n : ℕ} (M : Mat k n)
    (S V : Submodule k (Vec k n)) (sv : S≤V) (size : finrank k S+1=finrank k V) :
    let r := finrank k S-finrank k (restrictedMatrixRadical M S)
    let t := finrank k V-finrank k (restrictedMatrixRadical M V)
    r≤t ∧ t≤r+2 := by
  intro r t
  let B := restrictedMatrixRadical M V
  have sub : B≤V := inf_le_left
  have cap : B ⊓ S≤restrictedMatrixRadical M S := by
    intro x hx
    have ann := ((mem_restrictedMatrixRadical M V x).mp hx.1).2
    exact (mem_restrictedMatrixRadical M S x).mpr ⟨hx.2,fun z hz ↦ ann z (sv hz)⟩
  have a := Submodule.finrank_mono cap
  have b : finrank k (B ⊔ S : Submodule k _)≤finrank k V := Submodule.finrank_mono (sup_le sub sv)
  have c := B.finrank_sup_add_finrank_inf_eq S
  have d := restrictedMatrixRadical_hyperplaneBound M S V sv size
  change _≤finrank k B+1 at d
  have e := Submodule.finrank_mono sub
  have f : finrank k (restrictedMatrixRadical M S)≤finrank k S := Submodule.finrank_mono inf_le_left
  change finrank k S-finrank k (restrictedMatrixRadical M S)≤finrank k V-finrank k B ∧
    finrank k V-finrank k B≤finrank k S-finrank k (restrictedMatrixRadical M S)+2
  omega

/-- Read the rank of a quadratic polar on any injective ground frame. -/
theorem quadraticPolarFrame_rank {k : Type} [Field k] [NeZero (2:k)] {m n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (L : Vec k m →ₗ[k] Vec k n) (inj : Function.Injective L)
    (p : Vec k n) (M : Mat k m) (sym : M.IsSymm) (diagonal : ∀ x,quad M x=eval (L x) (polar F p)) :
    M.rank=finrank k L.range-finrank k (restrictedMatrixRadical (hessian F p) L.range) := by
  let J := L.toMatrix'
  let Q := hessian F p
  let A := Jᵀ*Q*J
  have j : J.mulVecLin=L := LinearMap.mulVecLin_toMatrix' L
  have asy : A.IsSymm := by
    dsimp [A,Matrix.IsSymm]
    rw [transpose_mul,transpose_mul,transpose_transpose,(hessian_isSymm F p).eq,Matrix.mul_assoc]
  have scale : A=(2:k) • M := by
    apply SixRegular.symmetricMatrix_of_quad sym asy
    intro x
    have d := (quadricHessian_spec (cubicPolar_homogeneous hom p)).2.2 (L x)
    change (L x) ⬝ᵥ cubicHessianMap F p *ᵥ (L x)=_ at d
    rw [cubicHessianMap_apply hom,←diagonal x] at d
    change x ⬝ᵥ (Jᵀ*Q*J) *ᵥ x=_
    rw [←mulVec_mulVec,←mulVec_mulVec,dotProduct_transpose_mulVec,dotProduct_comm _ (J*ᵥx)]
    simpa only [J,LinearMap.toMatrix'_mulVec] using d
  have g := flagFrame_gramRank J Q (j ▸ inj)
  change _+A.rank=m at g
  rw [j,scale,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (NeZero.ne (2:k)))] at g
  have wd := (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun k)
  change M.rank=finrank k L.range-finrank k (restrictedMatrixRadical Q L.range)
  omega

theorem quadricGroundPencil_offHyperplane_rank {k : Type} [Field k] [NeZero (2:k)] [NeZero (2:Alg k)]
    {m n R : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S : Submodule (Alg k) (Vec (Alg k) n)} {H : Submodule k (Vec k n)}
    (flag : normalFlag (geometric F) A S (baseSpace H) R)
    (L : Vec k m →ₗ[k] Vec k n) (inj : Function.Injective L)
    (sub : S≤baseSpace L.range) (size : finrank (Alg k) S+1=finrank (Alg k) (baseSpace L.range))
    (p : Vec k n) (off : p∉H) (M : Mat k m) (sym : M.IsSymm)
    (diagonal : ∀ x,quad M x=eval (L x) (polar F p)) : R≤M.rank ∧ M.rank≤R+2 := by
  let η := algebraMap k (Alg k)
  have out : extendVec η p∉baseSpace H := fun hx ↦ off
    ((show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H) ▸ (show p∈planeFieldPoints k (baseSpace H) from hx))
  have rg := offCentre_restrictedRadical (hom.map _) flag out
  change restrictedMatrixRadical (hessian (geometric F) (extendVec η p)) S=A at rg
  have fromS : finrank (Alg k) S-finrank (Alg k) A=R := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,dims⟩ := flag
    omega
  have span := quadraticPolarFrame_rank hom L inj p M sym diagonal
  rw [restrictedHessianRank_baseChange] at span
  change M.rank=finrank (Alg k) (baseSpace L.range)-finrank (Alg k) (restrictedMatrixRadical (hessian (geometric F) (extendVec η p)) (baseSpace L.range)) at span
  have bound := quadraticRestriction_hyperplaneRank (hessian (geometric F) (extendVec η p)) S (baseSpace L.range) sub size
  dsimp only at bound
  rwa [rg,fromS,←span] at bound

end DimensionGrowth
