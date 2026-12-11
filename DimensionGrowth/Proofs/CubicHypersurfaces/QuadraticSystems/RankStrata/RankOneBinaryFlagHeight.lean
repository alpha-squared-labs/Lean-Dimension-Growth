/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.PlaneIntersectionHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.TransverseFlagHeight
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Rank-one binary blocks in the count for codimension-two spans of maximal singular components.
Replacing a parameter row by the normal hyperplane saves the smallest parameter width in the
squared Plücker height of the linear quotient. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

/-- If the full gradient on S is one fixed normal times a nonzero square,
the zero hyperplane of that square in S is the rank-one flag radical. -/
theorem squareGradient_normalFlag {k : Type} [Field k] {n : ℕ} (F : Poly k n)
    (S : Submodule k (Vec k n)) (b a : Vec k n) (nb : b ≠ 0)
    (tangent : ∀ x ∈ S, dot b x = 0) (active : ∃ v ∈ S, dot a v ≠ 0)
    (grad : ∀ x ∈ S, ∀ j, eval x (pderiv j F) = (dot a x)^2 * b j) :
    normalFlag F (S ⊓ LinearMap.ker (dotProductEquiv k (Fin n) a)) S
      (LinearMap.ker (dotProductEquiv k (Fin n) b)) 1 := by
  let f := dotProductEquiv k (Fin n) a
  let g := dotProductEquiv k (Fin n) b
  let Q := Matrix.vecMulVec a a
  obtain ⟨v,hv,av⟩ := active
  have ng : g ≠ 0 := (dotProductEquiv k _).map_ne_zero_iff.mpr nb
  have nz : f.comp S.subtype ≠ 0 := fun h ↦ av (DFunLike.congr_fun h (⟨v,hv⟩ : S))
  have product (z x : Vec k n) : dot z (Q.mulVec x) = dot a x * dot a z := by
    change z ⬝ᵥ (Matrix.vecMulVec a a *ᵥ x) = (a ⬝ᵥ x)*(a ⬝ᵥ z)
    rw [Matrix.vecMulVec_mulVec,dotProduct_smul,dotProduct_comm z a]
    exact mul_comm _ _
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  rw [LinearMap.ker_comp,← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype] at dim
  refine ⟨inf_le_left,tangent,by simpa using g.finrank_ker_add_one_of_ne_zero ng,b,Q,nb,?_,rfl,?_,?_,dim⟩
  · ext i j
    exact mul_comm _ _
  · intro x hx j
    simpa only [quad,product,sq] using grad x hx j
  · ext x
    change (x ∈ S ∧ f x = 0) ↔ x ∈ S ∧ ∀ z ∈ S, dot z (Q.mulVec x) = 0
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨hx,fun z _ ↦ by rw [product,show dot a x = 0 from h,zero_mul]⟩
    · rintro ⟨hx,ann⟩
      exact ⟨hx,(mul_eq_zero.mp ((product v x).symm.trans (ann v hv))).resolve_right av⟩

/-- Intersect a proper space containing the full kernel with the
kernel of all but one row. A row which can be replaced always exists. -/
theorem kernel_intersection_omit_row {k : Type} [Field k] {n m : ℕ}
    (z : Fin (m+1) → Vec k n) (sur : Function.Surjective (Matrix.of z).mulVec)
    (H : Submodule k (Vec k n)) (proper : H ≠ ⊤) (incl : LinearMap.ker (Matrix.of z).mulVecLin ≤ H) :
    ∃ i : Fin (m+1), H ⊓ LinearMap.ker (Matrix.of (z ∘ i.succAbove)).mulVecLin =
      LinearMap.ker (Matrix.of z).mulVecLin := by
  classical
  let L := (Matrix.of z).mulVecLin
  choose v hv using fun i : Fin (m+1) ↦ sur (Pi.single i 1)
  have atV (i) : L (v i) = Pi.single i 1 := hv i
  obtain ⟨i,out⟩ : ∃ i, v i ∉ H := by
    by_contra! all
    apply proper
    apply top_unique
    intro x _
    let u := ∑ i, L x i • v i
    have vals : L u = L x := by
      ext j
      simp [u,map_sum,map_smul,atV,Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
    have diff : x-u ∈ LinearMap.ker L := LinearMap.mem_ker.mpr (by rw [map_sub,vals,sub_self])
    have inside := H.sum_mem (fun i (_ : i ∈ Finset.univ) ↦ H.smul_mem (L x i) (all i))
    exact (sub_add_cancel x u) ▸ H.add_mem (incl diff) inside
  refine ⟨i,?_⟩
  let V := LinearMap.ker (Matrix.of (z ∘ i.succAbove)).mulVecLin
  have value (x : Vec k n) (j : Fin m) :
      (Matrix.of (z ∘ i.succAbove)).mulVecLin x j = L x (i.succAbove j) := rfl
  ext x
  change x ∈ H ∧ x ∈ V ↔ L x = 0
  constructor
  · rintro ⟨inside,others⟩
    have row (j) (ne : j ≠ i) : L x j = 0 := by
      obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq ne
      exact congrFun (LinearMap.mem_ker.mp others) t
    have one : L x = L x i • Pi.single i 1 := by
      funext j
      by_cases eq : j = i
      · simp [eq]
      · simp [Pi.smul_apply,Pi.single_eq_of_ne eq,row j eq]
    have diff : x - L x i • v i ∈ LinearMap.ker L := LinearMap.mem_ker.mpr (by
      rw [map_sub,map_smul,atV,sub_eq_zero]; exact one)
    have scaled : L x i • v i ∈ H := by
      simpa only [sub_sub_cancel] using H.sub_mem inside (incl diff)
    have zero : L x i = 0 := by
      by_contra nz
      exact out ((H.smul_mem_iff nz).mp scaled)
    simpa [zero] using one
  · intro eq
    exact ⟨incl (LinearMap.mem_ker.mpr eq),LinearMap.mem_ker.mpr
      (funext fun j ↦ (value x j).trans (congrFun eq _))⟩

/-- For S given by the parameter rows, both its usual product bound
and the bound after replacing one row are used in J_S².
All heights and widths refer to the original coordinates. -/
theorem parameterKernel_relativeHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (m : ℕ) (z : Fin (m+1) → Vec K n) (R : Vec ℝ (m+1)) (T : ℝ)
      (H : Submodule K (Vec K n)), LinearIndependent K z → (∀ i, z i ∈ integralBox K n (R i)) →
      0 ≤ T → (∀ i, T ≤ R i) → H ≠ ⊤ → LinearMap.ker (Matrix.of z).mulVecLin ≤ H →
      planeHeight (LinearMap.ker (Matrix.of z).mulVecLin)^2 * T ≤
        C*planeHeight H*(∏ i, R i)^2 := by
  classical
  obtain ⟨D,hD,estimate⟩ := commonKernel_height_le_widths K n
  let f := ((2*n).factorial:ℝ)^finrank ℚ K
  have hf : 1 ≤ f := one_le_pow₀ (by exact_mod_cast Nat.factorial_pos (2*n))
  refine ⟨f*D^2,one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ hD),?_⟩
  intro m z R T H ind box pos lower proper incl
  obtain ⟨i,inter⟩ := kernel_intersection_omit_row z ind.mulVec_surjective H proper incl
  let S := LinearMap.ker (Matrix.of z).mulVecLin
  let V := LinearMap.ker (Matrix.of (z ∘ i.succAbove)).mulVecLin
  have usual := estimate (m+1) z R ind box
  have cut := estimate m (z ∘ i.succAbove) (R ∘ i.succAbove) (ind.comp _ Fin.succAbove_right_injective)
    (fun j ↦ box (i.succAbove j))
  have js : 0 ≤ planeHeight S := (Height.mulHeight_pos _).le
  have jh : 0 ≤ planeHeight H := (Height.mulHeight_pos _).le
  have full : planeHeight S ≤ f*(planeHeight H * planeHeight V) := by
    have mod := planeHeight_inf_mul_sup H V
    rw [show H ⊓ V = S from inter] at mod
    exact (le_mul_of_one_le_right js (Height.one_le_mulHeight _)).trans mod
  have widths (j) : 0 ≤ R j := pos.trans (lower j)
  have deleted : planeHeight S*T ≤ f*planeHeight H*D*(∏ i, R i) := calc
    _ ≤ (f*(planeHeight H*(D*∏ j : Fin m, R (i.succAbove j))))*R i := by
      apply mul_le_mul (full.trans ?_) (lower i) pos
      · exact mul_nonneg (zero_le_one.trans hf) (mul_nonneg jh (mul_nonneg (zero_le_one.trans hD)
          (Finset.prod_nonneg fun j _ ↦ widths (i.succAbove j))))
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cut jh) (zero_le_one.trans hf)
    _ = _ := by rw [Fin.prod_univ_succAbove R i]; ring
  calc
    _ = planeHeight S * (planeHeight S*T) := by ring
    _ ≤ (D*∏ i, R i)*(f*planeHeight H*D*(∏ i, R i)) :=
      mul_le_mul usual deleted (mul_nonneg js pos) (mul_nonneg (zero_le_one.trans hD)
        (Finset.prod_nonneg (fun i _ ↦ widths i)))
    _ = _ := by ring

/-- For a rank-one transverse square, the squared height of its
radical gains one full power of the smallest parameter width. -/
theorem rankOneBinaryFlag_kernelHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (F : Poly K n) (m : ℕ) (z : Fin (m+1) → Vec K n) (R : Vec ℝ (m+1))
      (T : ℝ) (U H : Submodule K (Vec K n)), geoForm 3 F → LinearIndependent K z →
      (∀ i, z i ∈ integralBox K n (R i)) → 0 ≤ T → (∀ i, T ≤ R i) →
      normalFlag F U (LinearMap.ker (Matrix.of z).mulVecLin) H 1 →
      planeHeight U^2*T ≤ C*coeffHeight F*(∏ i, R i)^2 := by
  obtain ⟨D,hD,relative⟩ := parameterKernel_relativeHeight K n
  obtain ⟨b,flag⟩ := transverseDeterminant K n
  let a := max 1 b
  have ha : 1 ≤ a := le_max_left ..
  refine ⟨a^2*D,one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) hD,?_⟩
  intro F m z R T U H geo ind box pos lower normal
  let S := LinearMap.ker (Matrix.of z).mulVecLin
  have proper : H ≠ ⊤ := by
    intro eq
    have dim := normal.2.2.1
    rw [eq,finrank_top,finrank_fin_fun] at dim
    omega
  have rel := relative m z R T H ind box pos lower proper normal.2.1
  have jh : 0 < planeHeight H := Height.mulHeight_pos _
  have jf : 0 < coeffHeight F := Height.mulHeight_pos _
  have js : 0 ≤ planeHeight S := (Height.mulHeight_pos _).le
  have ju : 0 ≤ planeHeight U := (Height.mulHeight_pos _).le
  have base := (flag F U S H 1 geo normal).1
  rw [Nat.cast_one,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at base
  have sq := pow_le_pow_left₀ (mul_nonneg ju (Real.sqrt_nonneg _))
    (base.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 b) (Real.sqrt_nonneg _)) js)) 2
  simp only [mul_pow,Real.sq_sqrt jf.le,Real.sq_sqrt jh.le] at sq
  apply (mul_le_mul_iff_left₀ jh).mp
  calc
    _ = (planeHeight U^2*planeHeight H)*T := by ring
    _ ≤ (a^2*coeffHeight F*planeHeight S^2)*T := mul_le_mul_of_nonneg_right sq pos
    _ ≤ (a^2*coeffHeight F)*(D*planeHeight H*(∏ i,R i)^2) := by
      rw [mul_assoc (a^2*coeffHeight F)]
      exact mul_le_mul_of_nonneg_left rel (mul_nonneg (sq_nonneg _) jf.le)
    _ = _ := by ring

end DimensionGrowth
