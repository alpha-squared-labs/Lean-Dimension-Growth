/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldTernaryFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFibreDifferences
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Lifting the ternary polars to displacements in the original box.
The height used for both the displacement lattice and the ternary
quotient is the height of the same original kernel. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def fourHeavyBaseMap (L : Vec k n →ₗ[k] Vec k 7) (σ : Equiv.Perm (Fin 7)) : Vec k n →ₗ[k] Vec k 3 :=
  LinearMap.pi fun i ↦ (LinearMap.proj (σ (i.castAdd 4))).comp L

def fourHeavyTopMap (L : Vec k n →ₗ[k] Vec k 7) (σ : Equiv.Perm (Fin 7)) : Vec k n →ₗ[k] Vec k 4 :=
  LinearMap.pi fun i ↦ (LinearMap.proj (σ (Fin.natAdd 3 i))).comp L

theorem fourHeavyBaseMap_surjective {L : Vec k n →ₗ[k] Vec k 7} (sur : Function.Surjective L)
    (σ : Equiv.Perm (Fin 7)) : Function.Surjective (fourHeavyBaseMap L σ) := by
  intro y
  obtain ⟨x,hx⟩ := sur ((Fin.append y (0 : Vec k 4)) ∘ σ.symm)
  exact ⟨x,funext fun i ↦ by simp [fourHeavyBaseMap,hx]⟩

theorem fourHeavyBaseMap_height (K : Type) [Field K] [NumberField K] (A : ℝ) (hA : 1 ≤ A) :
    ∃ D ≥ (1:ℝ), ∀ (L : Vec K 9 →ₗ[K] Vec K 7) (σ : Equiv.Perm (Fin 7)) (w : Vec ℝ 7) (H R : ℝ),
      Function.Surjective L → 1 ≤ H → H ≤ R → (∑ i : Fin 3, w (σ (i.castAdd 4))) ≤ 1 →
      (L '' integralBox K 9 1 ⊆ rectBox (fun i ↦ A*(A*H)^(w i))) →
      planeHeight (LinearMap.ker (fourHeavyBaseMap L σ)) ≤ D*R := by
  obtain ⟨c,hc,ker⟩ := commonKernel_height_le_widths K 9
  refine ⟨c*(A^3*A),one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) hA),?_⟩
  intro L σ w H R sur hH cap cost box
  let Z := fourHeavyBaseMap L σ
  let T (i : Fin 3) := A*(A*H)^(w (σ (i.castAdd 4)))
  let M := Z.toMatrix'
  have onto : Function.Surjective M.mulVec := fun y ↦ by
    obtain ⟨x,hx⟩ := fourHeavyBaseMap_surjective sur σ y
    exact ⟨x,(Z.toMatrix'_mulVec x).trans hx⟩
  have li : LinearIndependent K M.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,M.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp onto])
  have row (i : Fin 3) (j : Fin 9) : integralWidth (M.row i j) (T i) := by
    have unit : Pi.single j (1:K) ∈ integralBox K 9 1 := by
      constructor
      · intro l; by_cases eq : l = j <;> simp [eq,Pi.single_eq_of_ne,isIntegral_zero,isIntegral_one]
      · intro l v; by_cases eq : l = j <;> simp [eq,Pi.single_eq_of_ne,zero_pow finrank_pos.ne']
    exact box ⟨_,unit,rfl⟩ (σ (i.castAdd 4))
  have ht := ker 3 M.row T li (fun i ↦ ⟨fun j ↦ (row i j).1,fun j ↦ (row i j).2⟩)
  change planeHeight (LinearMap.ker Z.toMatrix'.mulVecLin) ≤ _ at ht
  rw [LinearMap.mulVecLin_toMatrix'] at ht
  have ho := one_le_mul_of_one_le_of_one_le hA hH
  have prod : (∏ i, T i) ≤ A^3*(A*H) := by
    simp only [T,Finset.prod_mul_distrib,Fin.prod_const]
    rw [← Real.rpow_sum_of_pos (zero_lt_one.trans_le ho)]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le ho cost).trans_eq (Real.rpow_one _)) (by positivity)
  calc
    _ ≤ _ := ht
    _ ≤ c*(A^3*(A*H)) := mul_le_mul_of_nonneg_left prod (zero_le_one.trans hc)
    _ ≤ c*(A^3*(A*R)) := by gcongr
    _ = _ := by ring

theorem fourHeavy_differenceImage (L : Vec k n →ₗ[k] Vec k 7) (σ : Equiv.Perm (Fin 7))
    (X : Set (Vec k n)) (p : Vec k n) :
    let Z := fourHeavyBaseMap L σ
    (originalDifferenceSpan {x ∈ X | Z x = Z p} p).map (fourHeavyTopMap L σ) =
      fibreDifferenceSpan (L '' X) (L p) (fun i : Fin 3 ↦ σ (i.castAdd 4)) (fun i : Fin 4 ↦ σ (Fin.natAdd 3 i)) := by
  intro Z
  rw [originalDifferenceSpan,Submodule.map_span,fibreDifferenceSpan]
  congr 1
  ext v
  constructor
  · rintro ⟨_,⟨x,⟨hx,same⟩,rfl⟩,rfl⟩
    exact ⟨L x,⟨⟨x,hx,rfl⟩,same⟩,funext fun i ↦ (congrFun (L.map_sub x p) _).symm⟩
  · rintro ⟨_,⟨⟨x,hx,rfl⟩,same⟩,rfl⟩
    exact ⟨x-p,⟨x,⟨hx,same⟩,rfl⟩,funext fun i ↦ congrFun (L.map_sub x p) _⟩

private def displacementDet (M : Vec k n →ₗ[k] Mat k 3) : Poly k n :=
  (Matrix.of fun i j ↦ functionalPolynomial ((LinearMap.proj j).comp ((LinearMap.proj i).comp M))).det

private theorem displacementDet_value (M : Vec k n →ₗ[k] Mat k 3) (x : Vec k n) :
    eval x (displacementDet M) = (M x).det := by
  rw [displacementDet,RingHom.map_det]
  congr 1
  ext i j
  exact eval_functionalPolynomial _ x

private theorem displacementDet_degree (M : Vec k n →ₗ[k] Mat k 3) : (displacementDet M).totalDegree ≤ 3 :=
  (totalDegree_det_le (M := Matrix.of fun i j ↦ functionalPolynomial ((LinearMap.proj j).comp ((LinearMap.proj i).comp M)))
    (d := 1) (fun _ _ ↦ (functionalPolynomial_hom _).totalDegree_le)).trans (by decide)

/-- In one light fibre every original point is encoded by a short original
displacement and one of four tags. Its polar is a smooth conic through
that same light value. -/
theorem fourHeavy_shortDisplacements (K : Type) [Field K] [NumberField K] :
    ∃ C ≥ (1:ℝ), ∀ (G : Poly K 7) (w : Vec ℝ 7) (L : Vec K 9 →ₗ[K] Vec K 7)
      (σ : Equiv.Perm (Fin 7)) (X : Set (Vec K 9)) (p : Vec K 9) (R : ℝ),
      G.IsHomogeneous 3 → normalWeights G w → (∀ i : Fin 4, 1/2 < w (σ (Fin.natAdd 3 i))) →
      1 ≤ R → X ⊆ integralBox K 9 R → p ∈ X →
      sortedFibreIsKernel (m := 3) (h := 4) G (L '' X) (L p) σ →
      fourHeavyRegularDifference G (L '' X) (L p) σ →
      let Z := fourHeavyBaseMap L σ
      let Q := (fourHeavyQuadrics G σ).comp (fourHeavyTopMap L σ)
      ∃ (tag : Vec K 9 → Fin 4) (f : Vec K 9 → Vec K 9), Function.Injective (fun x ↦ (tag x,f x)) ∧
        ∀ x ∈ X, Z x = Z p → Z (f x) = 0 ∧ f x ∈ integralBox K 9 (C*R) ∧
          geoForm 2 (Q (f x)) ∧ eval (Z p) (Q (f x)) = 0 := by
  obtain ⟨C,hC,chooseDir⟩ := shortFibre_openDirections K 9 3
  refine ⟨C,hC,?_⟩
  intro G w L σ X p R hom weights heavy hR box inside full reg Z Q
  let T := fourHeavyTopMap L σ
  let M := (quadricHessian K 3).comp Q
  let Y := {x ∈ X | Z x = Z p}
  let W := originalDifferenceSpan Y p
  have img := fourHeavy_differenceImage L σ X p
  change W.map T = _ at img
  have good : ∃ h ∈ W, eval h (displacementDet M) ≠ 0 := by
    obtain ⟨v,hv,nd⟩ := reg
    obtain ⟨h,hh,eq⟩ := img.ge hv
    refine ⟨h,hh,?_⟩
    rw [displacementDet_value]
    change (quadricHessian K 3 (fourHeavyQuadrics G σ (T h))).det ≠ 0
    rwa [eq]
  have kernel : W ≤ LinearMap.ker Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,⟨_,same⟩,rfl⟩
    exact LinearMap.mem_ker.mpr (by rw [map_sub,same,sub_self])
  obtain ⟨tag,f,inj,fit⟩ := chooseDir Y p R ⟨inside,rfl⟩ hR (fun _ hx ↦ box hx.1) _ (displacementDet_degree M) good
  refine ⟨tag,f,inj,?_⟩
  intro x hx eq
  obtain ⟨inW,small,nd⟩ := fit x ⟨hx,eq⟩
  have top := img.le (Submodule.mem_map_of_mem inW)
  have ev := full.le top
  refine ⟨kernel inW,small,ternaryHessian_geoForm (fourHeavyQuadrics_homogeneous hom σ (T (f x)))
    (fun z ↦ nd ((displacementDet_value M (f x)).trans z)),?_⟩
  exact (fourHeavyQuadrics_value hom weights σ heavy (T (f x)) (L p)).trans ev

end DimensionGrowth
