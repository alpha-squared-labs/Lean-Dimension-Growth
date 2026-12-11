/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.RestrictedPencilSampleHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputBorderHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputOriginalHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinaryQuotientFieldModel
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent

/-! A pencil on an original hyperplane that factors through a single
coefficient on a subspace U. Sampling its polars on the cofactor lifts
of the equations of U recovers every Plücker coordinate of the
coefficient kernel in U. -/
public noncomputable section
open Matrix Module MvPolynomial Height
namespace DimensionGrowth

theorem cofactorHessianSamples_height (K : Type) [Field K] [NumberField K] (n r : ℕ) :
    ∃ c≥(1:ℝ),∀ (F : Poly K n) (p : (Fin r→Fin n)→K), F.IsHomogeneous 3 →
      mulHeight (fun t : (Fin (r+1)→Fin n) × Fin n × Fin n ↦
        hessian F (binaryOutputLift p t.1) t.2.1 t.2.2)≤c*mulHeight p*coeffHeight F := by
  classical
  let I := Fin n × Fin n × Fin n
  let src := (Fin r→Fin n) × I
  let test (t : I) := ((aeval (R:=K) (Pi.single t.1 (1:K))).toLinearMap).comp
    ((pderiv t.2.1).toLinearMap.comp (pderiv t.2.2).toLinearMap)
  let Q (t : (Fin (r+1)→Fin n) × Fin n × Fin n) : MvPolynomial src K :=
    ∑ j : Fin (r+1), C ((-1:K)^j.val)*X (t.1 ∘ j.succAbove,t.1 j,t.2)
  have lin t : (Q t).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun j _ ↦ (isHomogeneous_X K _).C_mul _
  obtain ⟨a,ha,samples⟩ := fixedPolynomialFunctionals_height test 3
  obtain ⟨b,hb,price⟩ := Height.mulHeight_eval_le' lin
  refine ⟨max 1 (b*a),le_max_left ..,?_⟩
  intro F p hom
  let h (t : I) := hessian F (Pi.single t.1 1) t.2.1 t.2.2
  let z (t : src) := p t.1*h t.2
  have ht : mulHeight h≤a*coeffHeight F := samples F hom.totalDegree_le
  have eq (t) : eval z (Q t)=hessian F (binaryOutputLift p t.1) t.2.1 t.2.2 := by
    simp only [Q,map_sum,map_mul,eval_C,eval_X,z,h,binaryOutputLift,←cubicHessianMap_apply hom,map_sum,map_smul,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl (fun j _ ↦ (mul_assoc ..).symm)
  rw [←funext eq]
  calc
    _ ≤ b*mulHeight z := by simpa only [pow_one] using price z
    _ ≤ b*(mulHeight p*(a*coeffHeight F)) := mul_le_mul_of_nonneg_left
      ((segreHeight_le p h).trans (mul_le_mul_of_nonneg_left ht (mulHeight_pos _).le)) hb.le
    _ = (b*a)*mulHeight p*coeffHeight F := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (mulHeight_pos _).le) (mulHeight_pos _).le 

private theorem kernelMatrix {K : Type} [Field K] {n r : ℕ} (U : Submodule K (Vec K n)) (dim : finrank K U+r=n) :
    ∃ W : Matrix (Fin r) (Fin n) K, Function.Surjective W.mulVec ∧ W.mulVecLin.ker=U := by
  have e := U.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at e
  let b := (finBasisOfFinrankEq K (Vec K n ⧸ U) (show finrank K (Vec K n ⧸ U)=r by omega)).equivFun
  let W := b.toLinearMap.comp U.mkQ
  refine ⟨W.toMatrix',?_,?_⟩
  · have onto : Function.Surjective W := b.surjective.comp U.mkQ_surjective
    simpa only [←Matrix.coe_mulVecLin,LinearMap.mulVecLin_toMatrix'] using onto
  · rw [LinearMap.mulVecLin_toMatrix']
    ext x
    change b (U.mkQ x)=0 ↔ _
    rw [b.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero _

/-- Sampling the Hessians of a hyperplane section along U reads off
the Plücker coordinates of the section vertex E. The bordered minors
simultaneously retain the height of the fixed radical W and the r-th
power of the height of E. -/
theorem conicPolar_sectionRadicalHeight (K : Type) [Field K] [NumberField K] (n r : ℕ) (hr : 0<r) :
    ∃ c≥(1:ℝ),∀ (F : Poly K n) (H U W : Submodule K (Vec K n)), let E := sectionVertexSpace F H
      F.IsHomogeneous 3 → finrank K H+1=n → finrank K U+4=n → E≤U → finrank K E+1=finrank K U →
      finrank K W+r=finrank K H → (∀ v∈U,v∉E → restrictedMatrixRadical (hessian F v) H=W) →
      planeHeight W^2*planeHeight E^r≤c*coeffHeight F^r*planeHeight H^2*planeHeight U^r := by
  classical
  obtain ⟨b,hb,price⟩ := cofactorHessianSamples_height K n 4
  let c := (((1+(1+r)).factorial:ℝ)^finrank ℚ K)*b^r
  have cp : 1≤c := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast Nat.factorial_pos _)) (one_le_pow₀ hb)
  refine ⟨c,cp,?_⟩
  intro F H U D E hom dimH dimU inc dimE dimD regular
  obtain ⟨v,w,uv,unit,kernel⟩ := relativeHyperplane_equation inc dimE
  have out : v∉E := fun hv ↦ one_ne_zero (unit.symm.trans (show w v=0 from ((kernel.symm ▸ hv) : v∈U ⊓ w.ker).2))
  have radical := regular v uv out
  obtain ⟨W,sur,ker⟩ := kernelMatrix U dimU
  obtain ⟨T,surT,kerT⟩ := kernelMatrix H dimH
  let a := (dotProductEquiv K (Fin n)).symm w
  let P := prependFlagRow a W
  have val (x) : a ⬝ᵥ x=w x := DFunLike.congr_fun ((dotProductEquiv K (Fin n)).apply_symm_apply w) x
  have kerP : P.mulVecLin.ker=E := by
    ext x
    rw [←kernel]
    change P*ᵥx=0 ↔ x∈U ∧ w x=0
    rw [prependFlagRow_mulVec,val,←ker]
    exact ⟨fun eq ↦ ⟨funext fun j ↦ congrFun eq j.succ,congrFun eq 0⟩,fun ⟨z,y⟩ ↦ by
      rw [y,show W*ᵥx=0 from z]
      exact funext (Fin.cases rfl fun _ ↦ rfl)⟩
  have rankP := P.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,kerP,finrank_fin_fun] at rankP
  have independent {m} (A : Matrix (Fin m) (Fin n) K) (rk : A.rank=m) : LinearIndependent K A.row :=
    linearIndependent_iff_card_eq_finrank_span.mpr (by rw [Set.finrank,A.finrank_span_range_row,rk,Fintype.card_fin])
  have edim : finrank K E+5=n := calc
    _ = (finrank K E+1)+4 := by omega
    _ = n := (congrArg (·+4) dimE).trans dimU
  have pInd := independent P (Nat.add_right_cancel (rankP.trans ((Nat.add_comm 5 _).trans edim).symm))
  have htE : mulHeight (rowMinor P)=planeHeight E := (commonKernel_planeHeight P pInd).symm.trans (congrArg planeHeight kerP)
  have htU : mulHeight (rowMinor W)=planeHeight U := (commonKernel_planeHeight W (independent W (by
    simpa only [Fintype.card_fin] using Matrix.mulVec_surjective_iff_rank_eq_card.mp sur))).symm.trans (congrArg planeHeight ker)
  obtain ⟨j,nz⟩ := some_minor_ne_zero P pInd
  let M (j : Fin 5→Fin n) := hessian F (binaryOutputLift (rowMinor W) j)
  have sample (j) (x y : Vec K n) (hx : T*ᵥx=0) (hy : T*ᵥy=0) :
      x ⬝ᵥ M j *ᵥy=rowMinor P j*(x ⬝ᵥ hessian F v *ᵥ y) := by
    let z := binaryOutputLift (rowMinor W) j
    have pr : w z=rowMinor P j := (val z).symm.trans (binaryOutputLift_dot W j a)
    have uz : z∈U := ker ▸ (show z∈W.mulVecLin.ker from binaryOutputLift_in_kernel W j)
    have ez : z-rowMinor P j • v∈E := kernel ▸ (show z-rowMinor P j • v∈U ⊓ w.ker from
      ⟨U.sub_mem uz (U.smul_mem _ uv),by change w (z-_)=0; simp [pr,unit]⟩)
    have xh : x∈H := kerT ▸ (show x∈T.mulVecLin.ker from hx)
    have yh : y∈H := kerT ▸ (show y∈T.mulVecLin.ker from hy)
    let v' := z-rowMinor P j • v
    have zero (t) (ht : t∈H) : eval t (polar F v')=0 := ez.2 t ht
    have increment := quadric_normalIncrement (cubicPolar_homogeneous hom v') x y
    rw [zero _ (H.add_mem xh yh),zero _ xh,zero _ yh,zero_add,add_zero] at increment
    have ma : hessian F v'=M j-rowMinor P j • hessian F v := by
      simp only [v',z,M,←cubicHessianMap_apply hom,map_sub,map_smul]
    rw [show quadricHessian K n (polar F v')=hessian F v' from cubicHessianMap_apply hom v',ma,sub_mulVec,smul_mulVec] at increment
    change _=_
    have cancel := increment.symm
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,sub_eq_zero] at cancel
    simpa only [dotProduct_comm, (hessian_isSymm F v).dotProduct_mulVec_comm] using cancel
  have est := restrictedPencil_sampleHeight T surT (hessian F v) (hessian_isSymm F v) (rowMinor P)
    (fun h ↦ nz (congrFun h j)) M sample hr (by rwa [kerT,radical])
  rw [kerT,radical,htE] at est
  have hsize := price F (rowMinor W) hom
  rw [htU] at hsize
  calc
    _ ≤ ((1+(1+r)).factorial:ℝ)^finrank ℚ K*planeHeight H^2*mulHeight (fun t : (Fin 5→Fin n) × Fin n × Fin n ↦ M t.1 t.2.1 t.2.2)^r := est
    _ ≤ ((1+(1+r)).factorial:ℝ)^finrank ℚ K*planeHeight H^2*(b*planeHeight U*coeffHeight F)^r := by gcongr
    _ = _ := by simp only [c,mul_pow];ring

/-- If the restricted Hessian has radical U and rank three, cancelling
two powers of the height of U gives the smooth-conic coefficient bound. -/
theorem conicPolar_sectionHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ c≥(1:ℝ),∀ (F : Poly K n) (H U : Submodule K (Vec K n)), let E := sectionVertexSpace F H
      F.IsHomogeneous 3 → finrank K H+1=n → finrank K U+4=n → E≤U → finrank K E+1=finrank K U →
      (∀ v∈U,v∉E → restrictedMatrixRadical (hessian F v) H=U) →
      planeHeight E^3≤c*coeffHeight F^3*planeHeight H^2*planeHeight U := by
  obtain ⟨c,hc,bound⟩ := conicPolar_sectionRadicalHeight K n 3 (by decide)
  refine ⟨c,hc,?_⟩
  intro F H U E hom dimH dimU inc dimE regular
  have estimate := bound F H U U hom dimH dimU inc dimE (by omega) regular
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (mulHeight_pos _ : 0<planeHeight U))).mp
  change planeHeight U^2 * planeHeight E^3 ≤ planeHeight U^2 * (c*coeffHeight F^3*planeHeight H^2*planeHeight U)
  exact estimate.trans_eq (by ring)

end DimensionGrowth
