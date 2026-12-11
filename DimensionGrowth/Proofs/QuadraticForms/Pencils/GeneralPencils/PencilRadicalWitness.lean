/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.RestrictedPencilSampleHeight
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumOpenWitness
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexSubspaces
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.NormalFrameProjection
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Bounding an actual polar of prescribed rank on the original
common radical. A single homogeneous minor singles out the open set
where the rank is attained. Symmetry estimates the square of the
kernel height using that same polar in both arguments. -/

public noncomputable section
open Matrix Module MvPolynomial Height
namespace DimensionGrowth

theorem shortHessian_rankWitness (K : Type) [Field K] [NumberField K] (n j r : ℕ)
    (hj : 0<j) (hr : 0<r) :
    ∃ c≥(1:ℝ), ∀ (F : Poly K n) (A : Submodule K (Vec K n)), F.IsHomogeneous 3 →
      finrank K A=j → (∃ u∈A, r≤(hessian F u).rank) →
      ∃ u∈A, r≤(hessian F u).rank ∧ mulHeight u≤c*planeHeight A := by
  obtain ⟨a,ha,choose⟩ := minimumFrame_openWitness K n j r hj
  obtain ⟨d,hd,minima⟩ := latticeMinima K n
  refine ⟨a*d,one_le_mul_of_one_le_of_one_le ha hd,?_⟩
  rintro F A hom dim ⟨u,hu,rk⟩
  obtain ⟨p,q,minor⟩ := (flagFrame_rank_iff_minor _ _).mp rk
  let M : Mat (Poly K n) r := Matrix.of fun i j ↦ pderiv (p i) (pderiv (q j) F)
  have mh : M.det.IsHomogeneous r := detHom M (fun i j ↦
    (show (pderiv (q j) F).IsHomogeneous 2 from hom.pderiv).pderiv)
  let ι := algebraMap K (Alg K)
  have value (v : Vec K n) : eval (extendVec ι v) (map ι M.det)=ι (((hessian F v).submatrix p q).det) :=
    (MvPolynomial.map_eval ι v M.det).symm.trans (congrArg ι ((eval v).map_det M))
  obtain ⟨x,xA,nx,hh⟩ := choose A dim (map ι M.det) r (mh.map ι) hr le_rfl
    ⟨u,hu,(value u) ▸ (map_ne_zero ι).mpr minor⟩
  have high : r≤(hessian F x.rep).rank := (flagFrame_rank_iff_minor _ _).mpr
    ⟨p,q,fun z ↦ nx ((value x.rep).trans ((congrArg ι z).trans (map_zero ι)))⟩
  have size : finrank K A=(j-1)+1 := by omega
  have last := minimumTail_pow_le_product A size (by decide : 0<1)
  rw [pow_one,show j-1+1=j by omega] at last
  have rep : mulHeight x.rep=x.mulHeight := by
    simpa only [Projectivization.mulHeight_mk] using congrArg Projectivization.mulHeight x.mk_rep
  exact ⟨x.rep,xA,high,(rep.trans_le hh).trans
    ((mul_le_mul_of_nonneg_left (last.trans (minima A).2.1) (zero_le_one.trans ha)).trans_eq (mul_assoc ..).symm)⟩

private theorem fullRadical_eq_kernel {K : Type} [Field K] {n : ℕ} (M : Mat K n) :
    restrictedMatrixRadical M ⊤=M.mulVecLin.ker := by
  ext y
  rw [mem_restrictedMatrixRadical]
  exact ⟨fun h ↦ funext (fun i ↦ (single_one_dotProduct ..).symm.trans (h.2 (Pi.single i 1) Submodule.mem_top)),
    fun h ↦ ⟨Submodule.mem_top,fun x _ ↦ by change x ⬝ᵥ M *ᵥ y=0; rw [show M *ᵥ y=0 from h,dotProduct_zero]⟩⟩

/-- The symmetric rank-r matrix of a quadratic form bounds the square
of the original Plücker height of its kernel by its coefficient height
to the r-th power. -/
theorem quadratic_kernelHeight (K : Type) [Field K] [NumberField K] (n r : ℕ) (hr : 0<r) :
    ∃ D≥(1:ℝ), ∀ Q : Poly K n, Q.IsHomogeneous 2 → (quadricHessian K n Q).rank=r →
      planeHeight (quadricHessian K n Q).mulVecLin.ker^2≤D*coeffHeight Q^r := by
  let f (i : Unit × Fin n × Fin n) := ((aeval (R:=K) (0 : Vec K n)).toLinearMap).comp
    ((pderiv i.2.2).toLinearMap.comp (pderiv i.2.1).toLinearMap)
  obtain ⟨c,hc,coeff⟩ := fixedPolynomialFunctionals_height f 2
  let U : Submodule K (Vec K n) := ⊤
  let d : ℝ := ((0+(0+r)).factorial:ℝ)^finrank ℚ K*planeHeight U^2
  have hd : 1≤d := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast Nat.factorial_pos _))
    (one_le_pow₀ (one_le_mulHeight _))
  refine ⟨d*c^r,one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ hc),?_⟩
  intro Q hom rk
  let M := quadricHessian K n Q
  let W : Matrix (Fin 0) (Fin n) K := 0
  have ker : W.mulVecLin.ker=U := top_unique fun x _ ↦ funext (fun i ↦ i.elim0)
  have onto : Function.Surjective W.mulVec := fun _ ↦ ⟨0,Subsingleton.elim ..⟩
  have rank := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun,rk] at rank
  have price := restrictedPencil_sampleHeight W onto M (quadricHessian_spec hom).1 (fun _ : Unit ↦ (1:K))
    (fun h ↦ one_ne_zero (congrFun h ())) (fun _ ↦ M) (fun _ _ _ _ _ ↦ (one_mul _).symm) hr
    (by rw [ker,show U=⊤ from rfl,fullRadical_eq_kernel,finrank_top,finrank_fin_fun,Nat.add_comm]; exact rank)
  rw [ker,show restrictedMatrixRadical M U=M.mulVecLin.ker from fullRadical_eq_kernel M] at price
  have hz := one_le_pow₀ (one_le_mulHeight (fun _ : Unit ↦ (1:K))) (n:=r)
  have cost : mulHeight (fun t : Unit × Fin n × Fin n ↦ M t.2.1 t.2.2)≤c*coeffHeight Q :=
    coeff Q hom.totalDegree_le
  calc
    _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _) hz
    _ ≤ _ := price
    _ ≤ d*(c*coeffHeight Q)^r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mulHeight_pos _).le cost r) (zero_le_one.trans hd)
    _ = _ := by rw [mul_pow]; dsimp only [d]; ring

end DimensionGrowth
