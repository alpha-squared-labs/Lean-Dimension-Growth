/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHyperplane
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import Mathlib.Algebra.MvPolynomial.Funext

/-! Rational specialization of a nonzero generic Hessian minor and
the complementary rank bound on the normal hyperplane in the quadric-span count in effective rank eight. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private def hessianMinorPolynomial {k : Type} [Field k] {n r : ℕ}
    (F : Poly k n) (a b : Fin r → Fin n) : Poly k n :=
  (Matrix.of fun i j ↦ pderiv (a i) (pderiv (b j) F)).det

private theorem hessianMinor_eval {k : Type} [Field k] {n r : ℕ} (F : Poly k n)
    (a b : Fin r → Fin n) (x : Vec k n) :
    eval x (hessianMinorPolynomial F a b) = ((hessian F x).submatrix a b).det :=
  (eval x).map_det _

private theorem hessianMinor_map {k L : Type} [Field k] [Field L] {n r : ℕ}
    (φ : k →+* L) (F : Poly k n) (a b : Fin r → Fin n) :
    MvPolynomial.map φ (hessianMinorPolynomial F a b) = hessianMinorPolynomial (MvPolynomial.map φ F) a b := by
  dsimp only [hessianMinorPolynomial]
  rw [(MvPolynomial.map φ).map_det]
  apply congrArg Matrix.det
  ext i j
  simp [pderiv_map]

/-- A rank witnessed at any extension point is already attained or
exceeded at a point over the original infinite field. -/
theorem hessianRank_groundWitness {k L : Type} [Field k] [Infinite k] [Field L] {n r : ℕ}
    (φ : k →+* L) (F : Poly k n) (x : Vec L n) (rank : r ≤ (hessian (MvPolynomial.map φ F) x).rank) :
    ∃ y : Vec k n, r ≤ (hessian F y).rank := by
  obtain ⟨a,b,minor⟩ := (flagFrame_rank_iff_minor _ _).mp rank
  let P := hessianMinorPolynomial F a b
  have nz : P ≠ 0 := fun z ↦ minor (by
    rw [← hessianMinor_eval,← hessianMinor_map]
    change eval x (MvPolynomial.map φ P) = 0
    rw [z,map_zero,map_zero])
  obtain ⟨y,value⟩ : ∃ y : Vec k n, eval y P ≠ 0 := by
    by_contra! all
    exact nz (MvPolynomial.funext fun y ↦ (all y).trans (map_zero _).symm)
  exact ⟨y,(flagFrame_rank_iff_minor _ _).mpr ⟨a,b,fun h ↦ value ((hessianMinor_eval F a b y).trans h)⟩⟩

/-- At a ground point the rank cannot decrease after scalar extension. -/
theorem hessianRank_extendPoint {k L : Type} [Field k] [Field L] {n : ℕ} (φ : k →+* L)
    (F : Poly k n) (x : Vec k n) :
    (hessian F x).rank ≤ (hessian (MvPolynomial.map φ F) (extendVec φ x)).rank := by
  obtain ⟨a,b,det⟩ := (flagFrame_rank_iff_minor (hessian F x) _).mp le_rfl
  refine (flagFrame_rank_iff_minor _ _).mpr ⟨a,b,fun zero ↦ det (φ.injective ?_)⟩
  rw [← hessianMinor_eval,MvPolynomial.map_eval,hessianMinor_map,map_zero]
  exact (hessianMinor_eval _ a b _).trans zero

/-- Every pointwise cubic Hessian annihilates the original vertex. -/
theorem hessianRank_le_effective {k : Type} [Field k] [Infinite k] [NeZero (2:k)] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) (x : Vec k n) : (hessian F x).rank ≤ effective F := by
  let D := Fintype.linearCombination k fun i ↦ pderiv i F
  let M := hessian F x
  have sub : D.ker ≤ M.mulVecLin.ker := by
    intro v hv
    have zero : cubicHessianMap F v = 0 := LinearMap.mem_ker.mp ((cubicHessianMap_ker hom).symm ▸ hv)
    change (hessian F x) *ᵥ v = 0
    rw [cubicHessian_mul_swap hom,← cubicHessianMap_apply hom v,zero,zero_mulVec]
  have lower := Submodule.finrank_mono sub
  have dims := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at dims
  have size : effective F + finrank k D.ker = n := (vertex_kernel_rank F).2
  change M.rank ≤ effective F
  omega

/-- On the normal hyperplane the entire span is totally isotropic for
the original Hessian. Its codimension bounds the rank by twice that
codimension, with no restriction on the original vertex dimension. -/
theorem normalFlag_onHyperplane_hessianRank {k : Type} [Field k] [NeZero (2:k)] {n R c : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) {A S H : Submodule k (Vec k n)}
    (flag : normalFlag F A S H R) (width : finrank k S+c=n) (x : Vec k n) (hx : x ∈ H) :
    (hessian F x).rank ≤ 2*c := by
  obtain ⟨_,_,_,y,Q,_,sym,hyper,grad,_,_⟩ := flag
  let M := hessian F x
  have van : x ⬝ᵥ y = 0 := (dotProduct_comm _ _).trans ((Set.ext_iff.mp hyper x).mp hx)
  have iso (p) (hp : p ∈ S) (z) (hz : z ∈ S) : z ⬝ᵥ M *ᵥ p = 0 := by
    rw [show M = _ from rfl,cubicHessian_triple_swap hom,normalGradient_hessianPair hom sym grad hz hp,
      dotProduct_smul,van,smul_zero]
  have rad : restrictedMatrixRadical M ⊤ = M.mulVecLin.ker := by
    ext v
    rw [mem_restrictedMatrixRadical]
    simp only [Submodule.mem_top,true_and,forall_const,LinearMap.mem_ker,Matrix.mulVecLin_apply]
    refine ⟨fun all ↦ funext fun i ↦ ?_,fun zero _ ↦ by simp [zero,dot]⟩
    simpa [dot,Pi.single_apply,dotProduct] using all (Pi.single i 1)
  have cap := restrictedMatrix_isotropicDimension M S ⊤ le_top iso
  rw [rad,finrank_top,finrank_fin_fun] at cap
  have rk := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at rk
  change finrank k S + finrank k S ≤ n + finrank k M.mulVecLin.ker at cap
  change M.rank + finrank k M.mulVecLin.ker = n at rk
  change M.rank ≤ 2*c
  omega

end DimensionGrowth
