/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.RelativeSplitQuadricHeight
import all DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.RelativeSplitQuadricHeight
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SplitPolarFrameHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ConicPolarCofactorHeight

/-! Simultaneous height of the linear quotients of the rank-two pencil.
The same cofactor arrays measure the common factor and the bilinear map
on the two original subspaces. -/
public noncomputable section
open Matrix Module MvPolynomial Height
namespace DimensionGrowth.FiveSingleLine

variable {k : Type} [Field k] {n : ℕ}

/-- The cofactor test with the selected columns lies in the row kernel. -/
@[expose] def kernelTest {m : ℕ} (A : Matrix (Fin m) (Fin n) k) (i : Fin (m+1) → Fin n) : A.mulVecLin.ker :=
  ⟨binaryOutputLift (rowMinor A) i,binaryOutputLift_in_kernel A i⟩

/-- Sample both variables on the integral cofactor arrays of the two kernels. -/
@[expose] def pencilTests {m r : ℕ} (A : Matrix (Fin m) (Fin n) k) (W : Matrix (Fin r) (Fin n) k)
    (J : A.mulVecLin.ker →ₗ[k] (W.mulVecLin.ker →ₗ[k] k))
    (p : (Fin (m+1) → Fin n) × (Fin (r+1) → Fin n)) : k := J (kernelTest A p.1) (kernelTest W p.2)

private theorem kernelTest_detect {m : ℕ} (A : Matrix (Fin m) (Fin n) k) (sur : Function.Surjective A.mulVec)
    (l : A.mulVecLin.ker →ₗ[k] k) (van : ∀ i,l (kernelTest A i)=0) : l=0 := by
  obtain ⟨f,extend⟩ := l.exists_extend
  have read (x : A.mulVecLin.ker) : f x.val=l x := DFunLike.congr_fun extend x
  by_contra off
  obtain ⟨x,nx⟩ : ∃ x,l x≠0 := by by_contra! z;exact off (LinearMap.ext z)
  have active : ∃ p∈A.mulVecLin.ker,f p≠0 := ⟨x,x.property,(read x).trans_ne nx⟩
  let row := (dotProductEquiv k (Fin n)).symm f
  let U := prependFlagRow row A
  obtain ⟨su,_⟩ := nextPolarRow A sur f active
  have ind : LinearIndependent k U.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,U.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp su])
  obtain ⟨i,ni⟩ := some_minor_ne_zero U ind
  have eq : row ⬝ᵥ (kernelTest A i).val=f (kernelTest A i).val :=
    DFunLike.congr_fun ((dotProductEquiv k (Fin n)).apply_symm_apply f) _
  exact ni ((binaryOutputLift_dot A i row).symm.trans (eq.trans ((read _).trans (van i))))

theorem pencilTests_ne_of_rankTwo {m r : ℕ} (A : Matrix (Fin m) (Fin n) k) (W : Matrix (Fin r) (Fin n) k)
    (sa : Function.Surjective A.mulVec) (sw : Function.Surjective W.mulVec)
    (J : A.mulVecLin.ker →ₗ[k] (W.mulVecLin.ker →ₗ[k] k)) (rank : finrank k J.range=2) : pencilTests A W J≠0 := by
  intro zero
  have van (i) : J (kernelTest A i)=0 := kernelTest_detect W sw _ (fun j ↦ congrFun zero (i,j))
  have other (y) : J.flip y=0 := kernelTest_detect A sa _ (fun i ↦ DFunLike.congr_fun (van i) y)
  have dead : J=0 := LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ DFunLike.congr_fun (other y) x
  rw [LinearMap.range_eq_bot.mpr dead,finrank_bot] at rank
  omega

/-- A common factor in T contributes its full hyperplane height to
the height of the bilinear array sampled on H and T. -/
theorem pencilTests_height (K : Type) [Field K] [NumberField K] (n m r : ℕ) :
    ∃ C≥(1:ℝ),∀ (F : Poly K n) (A : Matrix (Fin m) (Fin n) K) (W : Matrix (Fin r) (Fin n) K)
      (z : Vec K n →ₗ[K] K) (J : A.mulVecLin.ker →ₗ[K] (W.mulVecLin.ker →ₗ[K] K)),
      F.IsHomogeneous 3 → Function.Surjective A.mulVec → Function.Surjective W.mulVec →
      (∃ x∈W.mulVecLin.ker,z x≠0) → pencilTests A W J≠0 →
      (∀ (h : A.mulVecLin.ker) (x : W.mulVecLin.ker),eval x.val (polar F h.val)=z x.val*J h x) →
      planeHeight (W.mulVecLin.ker ⊓ z.ker)*mulHeight (pencilTests A W J) ≤
        C*coeffHeight F*planeHeight A.mulVecLin.ker*planeHeight W.mulVecLin.ker^2 := by
  classical
  obtain ⟨b,hb,price⟩ := cofactorHessianSamples_height K n m
  let c : ℝ := max ((r+1:ℕ):ℝ) 2
  have hc : (1:ℝ)≤c := (by norm_num : (1:ℝ)≤2).trans (le_max_right ..)
  let d := (c^4)^finrank ℚ K
  refine ⟨d*b,one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ hc)) hb,?_⟩
  intro F A W z J hom sa sw active nonzero split
  let row := (dotProductEquiv K (Fin n)).symm
  let U := prependFlagRow (row z) W
  obtain ⟨su,ku⟩ := nextPolarRow W sw z active
  have ind {m} (T : Matrix (Fin m) (Fin n) K) (onto : Function.Surjective T.mulVec) : LinearIndependent K T.row :=
    linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Set.finrank,T.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp onto])
  obtain ⟨i,ni⟩ := some_minor_ne_zero U (ind U su)
  obtain ⟨a,na⟩ := some_minor_ne_zero W (ind W sw)
  let _ : Nonempty (Fin n) := ⟨i 0⟩
  let P := pencilTests A W J
  obtain ⟨j,nj⟩ := Function.ne_iff.mp nonzero
  let E (t : (Fin (m+1)→Fin n) × Fin n × Fin n) := hessian F (kernelTest A t.1).val t.2.1 t.2.2
  let Y (s : (Fin r → Fin n) × (Fin (m+1)→Fin n) × Fin n × Fin n) := (rowMinor W s.1)^2*E s.2
  let Z (s : (Fin (r+1)→Fin n) × (Fin (m+1)→Fin n) × (Fin (r+1)→Fin n)) := rowMinor U s.1*P s.2
  have lookup (s j₁ j₂) (v : AbsoluteValue K ℝ) {d : ℝ} (hd : 1≤d) (cost : IsNonarchimedean v ∨ ((r+1:ℕ)≤d ∧ 2≤d)) :
      v ((2:K)*rowMinor U s*P (j₁,j₂))≤d^4*(⨆ h,v (rowMinor W h))^2*(⨆ t,v (E t)) := by
    let h := kernelTest A j₁
    obtain ⟨l,extL⟩ := (J h).exists_extend
    have agree (x : W.mulVecLin.ker) : l x.val=J h x := DFunLike.congr_fun extL x
    have values (x : W.mulVecLin.ker) : eval x.val (polar F h.val)=z x.val*l x.val := (split h x).trans (congrArg (z x.val*·) (agree x).symm)
    have read (w : Vec K n →ₗ[K] K) (x : Vec K n) : row w ⬝ᵥ x=w x := DFunLike.congr_fun ((dotProductEquiv K _).apply_symm_apply w) x
    have pair (x y : Vec K n) (hx : W*ᵥx=0) (hy : W*ᵥy=0) :
        x ⬝ᵥ hessian F h.val*ᵥy=(row z ⬝ᵥ x)*(row l ⬝ᵥ y)+(row z ⬝ᵥ y)*(row l ⬝ᵥ x) := by
      have q := quadric_normalIncrement (cubicPolar_homogeneous hom h.val) x y
      rw [values ⟨x+y,W.mulVecLin.ker.add_mem hx hy⟩,values ⟨x,hx⟩,values ⟨y,hy⟩,map_add,map_add,
        show quadricHessian K n (polar F h.val)=hessian F h.val from cubicHessianMap_apply hom h.val,dotProduct_comm (_*ᵥy) x] at q
      simp only [read];linear_combination -q
    have loc := splitMatrix_place W (hessian F h.val) (row z) (row l) pair v hd cost s j₂
    have val : rowMinor (prependFlagRow (row l) W) j₂=P (j₁,j₂) :=
      (binaryOutputLift_dot W j₂ (row l)).symm.trans ((read _ _).trans (agree (kernelTest W j₂)))
    rw [val] at loc
    apply loc.trans
    gcongr
    apply ciSup_le
    intro pair
    exact Finite.le_ciSup (fun t ↦ v (E t)) (j₁,pair)
  have arch : ((r+1:ℕ):ℝ)≤c ∧ 2≤c := ⟨le_max_left ..,le_max_right ..⟩
  have ne : E≠0 := by
    intro eq
    let v := (Classical.arbitrary (NumberField.InfinitePlace K)).val
    have bound := lookup i j.1 j.2 v hc (Or.inr arch)
    rw [eq] at bound
    simp only [Pi.zero_apply,map_zero,ciSup_const,mul_zero] at bound
    exact (v.pos (mul_ne_zero (mul_ne_zero (by norm_num) ni) nj)).not_ge bound
  obtain ⟨e,en⟩ := Function.ne_iff.mp ne
  have nz : Y≠0 := fun eq ↦ mul_ne_zero (pow_ne_zero 2 na) en (congrFun eq (a,e))
  have loc (v : AbsoluteValue K ℝ) {d : ℝ} (hd : 1≤d) (cost : IsNonarchimedean v ∨ ((r+1:ℕ)≤d ∧ 2≤d)) (s) :
      v (((2:K) • Z) s)≤d^4*(⨆ i,v (Y i)) := by
    obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f:=fun i ↦ v (rowMinor W i))
    obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f:=fun j ↦ v (E j))
    have est := lookup s.1 s.2.1 s.2.2 v hd cost
    rw [←hi,←hj,mul_assoc (d^4),←map_pow,←map_mul] at est
    exact (show v (((2:K) • Z) s)=v ((2:K)*rowMinor U s.1*P s.2) from congrArg v (mul_assoc ..).symm).le.trans
      (est.trans (mul_le_mul_of_nonneg_left (Finite.le_ciSup (fun i ↦ v (Y i)) (i,j)) (pow_nonneg (zero_le_one.trans hd) _)))
  have raw := height_of_placeBounds ((2:K) • Z) nz (one_le_pow₀ hc (n:=4)) (fun v s ↦ loc v hc (Or.inr arch) s)
    (fun v hv s ↦ by simpa using loc v le_rfl (Or.inl hv) s)
  rw [mulHeight_smul_eq_mulHeight _ (by norm_num : (2:K)≠0),NumberField.totalWeight_eq_finrank] at raw
  have py : mulHeight Y=mulHeight (rowMinor W)^2*mulHeight E := by
    simpa only [Y,Pi.pow_apply,mulHeight_pow] using mulHeight_fun_mul_eq
      (show (rowMinor W)^2≠0 from fun eq ↦ pow_ne_zero 2 na (congrFun eq a)) ne
  have pz : mulHeight Z=mulHeight (rowMinor U)*mulHeight P := mulHeight_fun_mul_eq (fun eq ↦ ni (congrFun eq i)) nonzero
  rw [pz,py,←commonKernel_planeHeight W (ind _ sw),←commonKernel_planeHeight U (ind _ su),ku] at raw
  have es := price F (rowMinor A) hom
  rw [←commonKernel_planeHeight A (ind _ sa)] at es
  calc _ ≤ d*(planeHeight W.mulVecLin.ker^2*mulHeight E) := raw
       _ ≤ d*(planeHeight W.mulVecLin.ker^2*(b*planeHeight A.mulVecLin.ker*coeffHeight F)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left es (sq_nonneg _)) (zero_le_one.trans (one_le_pow₀ (one_le_pow₀ hc)))
       _ = _ := by ring

end DimensionGrowth.FiveSingleLine
