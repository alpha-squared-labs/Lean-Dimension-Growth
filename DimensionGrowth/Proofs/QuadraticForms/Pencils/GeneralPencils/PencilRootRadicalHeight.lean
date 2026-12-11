/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.HyperplaneHessianSamples
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilRootMembers
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.TernaryOutputs.NineTernaryUniformSlice
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator

/-! The second height inequality at the distinguished root in the regular quotient count in eight
effective variables. For v in H outside S, the determinant on (H/S) × (S/R)² is measured without
any height cost for a choice of quotient coordinates. -/

public noncomputable section
open Matrix Module MvPolynomial Height
namespace DimensionGrowth

/-- Complete a prescribed rational hyperplane containing a codimension
two subspace to a frame for that subspace, with both normal lifts. -/
theorem pencilNormalPair_frame {k : Type} [Field k] {n : ℕ} (S : Submodule k (Vec k n))
    (sd : finrank k S+2=n) (a : Vec k n) (na : a≠0) (inside : S≤(dotProductEquiv k _ a).ker) :
    ∃ (t v w : Vec k n), let W := Matrix.of ![a,t]
      Function.Surjective W.mulVec ∧ W.mulVecLin.ker=S ∧ W *ᵥ v=![0,1] ∧ W *ᵥ w=![1,0] := by
  classical
  let U := coordinateAnnihilator S
  have ud : finrank k U=2 := by have h := coordinateAnnihilator_rank S; change finrank k S+finrank k U=n at h; omega
  have larger : ¬U≤k ∙ a := by
    intro h
    have dim := Submodule.finrank_mono h
    rw [ud,finrank_span_singleton na] at dim
    omega
  obtain ⟨t,ht,nt⟩ := Set.not_subset.mp larger
  let W : Matrix (Fin 2) (Fin n) k := Matrix.of ![a,t]
  have ind : LinearIndependent k W.row := linearIndependent_fin2.mpr ⟨fun z ↦ nt (by
    rw [show t=0 from z]; exact Submodule.zero_mem _),fun c eq ↦ by
    change c • t=a at eq
    have nc : c≠0 := fun z ↦ na (by simpa [z] using eq.symm)
    exact nt (Submodule.mem_span_singleton.mpr ⟨c⁻¹,by rw [←eq,smul_smul,inv_mul_cancel₀ nc,one_smul]⟩)⟩
  have onto := ind.mulVec_surjective
  have sub : S≤W.mulVecLin.ker := by
    intro x hx
    funext i
    fin_cases i
    · exact inside hx
    · exact (mem_coordinateAnnihilator S t).mp ht x hx
  have dim := W.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  change 2+finrank k W.mulVecLin.ker=n at dim
  obtain ⟨v,hv⟩ := onto ![0,1]
  obtain ⟨w,hw⟩ := onto ![1,0]
  have size : finrank k W.mulVecLin.ker≤finrank k S := by omega
  exact ⟨t,v,w,onto,(Submodule.eq_of_le_of_finrank_le sub size).symm,hv,hw⟩

private theorem hessian_vanishes_on_containedSpace {k : Type} [Field k] [CharZero k] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) {S : Submodule k (Vec k n)}
    (van : ∀ x∈S, eval x F=0) {v x y : Vec k n} (hv : v∈S) (hx : x∈S) (hy : y∈S) :
    x ⬝ᵥ hessian F v *ᵥ y=0 := by
  rw [←cubicMixedPolar_hessian hom]
  exact polar_vanishes_on_subspace (polar_vanishes_on_subspace (polar_vanishes_on_subspace van hv) hx) hy 0 S.zero_mem

/-- If W has rows a,t and v maps to (0,1), then every integral
coordinate sample on ker(a) restricts to the indicated multiple of
the Hessian at v. The scalars are precisely the maximal minors of W. -/
theorem pencilNormalPair_sample {k : Type} [Field k] [CharZero k] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) (a t v : Vec k n)
    (van : ∀ x∈(Matrix.of ![a,t]).mulVecLin.ker, eval x F=0)
    (hv : (Matrix.of ![a,t]) *ᵥ v=![0,1]) (j : Fin 2 → Fin n) (x y : Vec k n)
    (hx : (Matrix.of ![a,t]) *ᵥ x=0) (hy : (Matrix.of ![a,t]) *ᵥ y=0) :
    x ⬝ᵥ hessian F (normalPairDirection a j) *ᵥ y=rowMinor (Matrix.of ![a,t]) j*(x ⬝ᵥ hessian F v *ᵥ y) := by
  let W := Matrix.of ![a,t]
  let p := normalPairDirection a j
  let z := rowMinor W j
  have mem : p-z • v∈W.mulVecLin.ker := by
    change W *ᵥ (p-z • v)=0
    rw [mulVec_sub,mulVec_smul,hv]
    funext i
    fin_cases i
    · change a ⬝ᵥ p-z*0=0
      rw [normalPairDirection_tangent,mul_zero,sub_zero]
    · change t ⬝ᵥ p-z*1=0
      rw [normalPairDirection_dot,mul_one,sub_self]
  have dead := hessian_vanishes_on_containedSpace hom van mem hx hy
  have changeH : hessian F (p-z • v)=hessian F p-z • hessian F v := by
    simp only [←cubicHessianMap_apply hom,map_sub,map_smul]
  simpa only [changeH,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_eq_zero] using dead

/-- On the original tangent space S, let R be the radical of the
member at v and r its rank. The bound is uniform in the hyperplane,
the two normal coordinates and the equation. -/
theorem pencilRoot_radicalHeight (K : Type) [Field K] [NumberField K] (n r : ℕ) (two : 2≤r) :
    ∃ C≥(1:ℝ), ∀ (F : Poly K n) (a t v : Vec K n), F.IsHomogeneous 3 → a≠0 →
      let W := Matrix.of ![a,t]
      let S := W.mulVecLin.ker
      let R := restrictedMatrixRadical (hessian F v) S
      Function.Surjective W.mulVec → W *ᵥ v=![0,1] → (∀ x∈S, eval x F=0) → finrank K R+r=finrank K S →
        planeHeight R^2*planeHeight S^(r-2)≤C*coeffHeight F^r*planeHeight (dotProductEquiv K _ a).ker^r := by
  obtain ⟨c,hc,price⟩ := hyperplaneHessianSamples_height K n
  let m : ℝ := ((2+(2+r)).factorial:ℝ)^finrank ℚ K
  have hm : 1≤m := one_le_pow₀ (by exact_mod_cast Nat.factorial_pos _)
  refine ⟨m*c^r,one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ hc),?_⟩
  intro F a t v hom na W S R onto hv van rk
  have independent : LinearIndependent K W.row := linearIndependent_iff_card_eq_finrank_span.mpr (by
    rw [Set.finrank,W.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp onto])
  obtain ⟨j,nj⟩ := some_minor_ne_zero W independent
  have nz : rowMinor W≠0 := fun z ↦ nj (congrFun z j)
  have ht := restrictedPencil_sampleHeight W onto (hessian F v) (hessian_isSymm F v) (rowMinor W) nz
    (fun j ↦ hessian F (normalPairDirection a j)) (pencilNormalPair_sample hom a t v van hv) (by omega) rk
  have hS : planeHeight S=mulHeight (rowMinor W) := commonKernel_planeHeight W independent
  rw [←hS] at ht
  have positive : 0<planeHeight S := mulHeight_pos _
  have vHeight := price F a hom na
  rw [←planeHeight_dotKernel a na] at vHeight
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos positive)).mp
  calc
    _ = planeHeight R^2*planeHeight S^r := by rw [mul_assoc,←pow_add,show r-2+2=r by omega]
    _ ≤ m*planeHeight S^2*_ := ht
    _ ≤ m*planeHeight S^2*((c*planeHeight (dotProductEquiv K _ a).ker*coeffHeight F)^r) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mulHeight_pos _).le vHeight _)
        (mul_nonneg (zero_le_one.trans hm) (sq_nonneg _))
    _ = _ := by simp only [mul_pow]; ring

end DimensionGrowth
