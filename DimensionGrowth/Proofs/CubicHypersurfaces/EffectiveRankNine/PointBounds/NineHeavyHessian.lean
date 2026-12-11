/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineTwelveReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpacePolarTensor
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianWitness
import Mathlib.Algebra.MvPolynomial.Funext

/-! In twelve original coordinates an unaffordable nine-variable quotient
has identically singular Hessian. Its eighth minors also vanish on a
specified coordinate space of the same weighted quotient. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

theorem cubicMixedPolar_hessian {k : Type} [Field k] {n : ℕ} {G : Poly k n}
    (hom : G.IsHomogeneous 3) (x y z : Vec k n) :
    cubicMixedPolar G x y z = y ⬝ᵥ (hessian G x) *ᵥ z := by
  rw [cubicMixedPolar_matrix]
  exact congrArg (fun M : Mat k n ↦ y ⬝ᵥ M *ᵥ z) (cubicHessianMap_apply hom x)

/-- Every surviving entry in a Hessian minor pays both its row and
column weights and the least weight permitted in its point. -/
theorem hessianMinor_weight {k : Type} [Field k] {n r : ℕ} {G : Poly k n} {w : Vec ℝ n}
    (hom : G.IsHomogeneous 3) (weights : normalWeights G w) (x : Vec k n) {t : ℝ}
    (support : supportedAtWeight w t x) (p q : Fin r → Fin n)
    (minor : ((hessian G x).submatrix p q).det ≠ 0) :
    r*t + (∑ i,w (p i)) + (∑ i,w (q i)) ≤ r := by
  classical
  let e (j : Fin n) : Vec k n := Pi.single j 1
  have axis (j : Fin n) : supportedAtWeight w (w j) (e j) := by
    intro i nz
    by_contra! lt
    exact nz (Pi.single_eq_of_ne (show i≠j from fun eq ↦ lt_irrefl _ (eq ▸ lt)) _)
  rw [det_apply] at minor
  obtain ⟨σ,_,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero minor
  have nzprod : (∏ i, hessian G x (p (σ i)) (q i)) ≠ 0 := by
    intro zero
    exact nz (by simp only [Matrix.submatrix_apply,zero,smul_zero])
  have term (i : Fin r) : t+w (p (σ i))+w (q i) ≤ 1 := by
    apply cubicMixedPolar_weight weights support (axis _) (axis _)
    rw [cubicMixedPolar_hessian hom]
    simpa only [e,single_one_dotProduct,mulVec_single_one,Matrix.col_apply] using
      Finset.prod_ne_zero_iff.mp nzprod i (Finset.mem_univ _)
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ term i
  simpa only [Finset.sum_add_distrib,Equiv.sum_comp σ (fun i ↦ w (p i)),Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using sum

private theorem nineDeleted_weight_le {k : Type} [Field k] {G : Poly k 9} {w : Vec ℝ 9}
    (geo : geoForm 3 G) (rank : effective G=9) (weights : normalWeights G w)
    (p : Fin 9) (largest : ∀ j,w j ≤ w p) :
    (∑ i ∈ Finset.univ.erase p,w i) ≤ 4*w p+4/3 := by
  let σ := Tuple.sort w
  let u := w ∘ σ
  have triple : u 0+u 2+u 5 ≤ 1 := nineVariable_binaryPartialWeights geo.1 rank weights
  have second : u 1 ≤ 1/3 := nineVariable_secondWeight geo weights
  have bound (j : Fin 9) : u j ≤ w p := largest _
  have total : ∑ i,w i=u 0+u 1+u 2+u 3+u 4+u 5+u 6+u 7+u 8 := by
    rw [← Equiv.sum_comp σ w]
    simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
    rfl
  have del := Finset.univ.sum_erase_add w (Finset.mem_univ p)
  linarith [bound 3,bound 4,bound 6,bound 7,bound 8]

/-- The full Hessian cannot occur at any geometric point. An eighth
minor at a point supported in weights at least `1/76` is impossible
as well, even when its row set differs from its column set. -/
theorem nineHeavyWeights_hessianRanks {K : Type} [Field K] {G : Poly K 9} {w : Vec ℝ 9}
    (geo : geoForm 3 G) (rank : effective G=9) (weights : normalWeights G w)
    (p : Fin 9) (largest : ∀ i,w i ≤ w p) (excess : 75/19 < ∑ i ∈ Finset.univ.erase p,w i) :
    149/228 < w p ∧ ∀ x : Vec (Alg K) 9, (hessian (geometric G) x).rank ≤ 8 ∧
      (supportedAtWeight w (1/76) x → (hessian (geometric G) x).rank ≤ 7) := by
  classical
  have large : 149/228 < w p := by linarith [nineDeleted_weight_le geo rank weights p largest]
  have del := Finset.univ.sum_erase_add w (Finset.mem_univ p)
  have original : normalWeights (geometric G) w := by
    refine ⟨weights.1,fun a ha ↦ weights.2 a ?_⟩
    simpa only [geometric,support_map_of_injective _ (algebraMap K (Alg K)).injective] using ha
  have hom := geo.1.map (algebraMap K (Alg K))
  refine ⟨large,fun x ↦ ⟨?_,?_⟩⟩
  · by_contra! full
    obtain ⟨a,b,minor⟩ := (flagFrame_rank_iff_minor (hessian (geometric G) x) 9).mp full
    have perm (f : Fin 9 ↪ Fin 9) : (∑ i,w (f i)) = ∑ i,w i :=
      Equiv.sum_comp (Equiv.ofBijective f ((Finite.injective_iff_bijective).mp f.injective)) w
    have price := hessianMinor_weight hom original x (t:=0) (fun i _ ↦ (weights.1 i).1) a b minor
    rw [perm a,perm b,mul_zero,zero_add] at price
    norm_num at price
    linarith
  · intro supported
    by_contra! high
    obtain ⟨a,b,minor⟩ := (flagFrame_rank_iff_minor (hessian (geometric G) x) 8).mp high
    have dropped (f : Fin 8 ↪ Fin 9) : (∑ i,w i) ≤ (∑ i,w (f i))+w p := by
      obtain ⟨e,h⟩ := Equiv.Perm.exists_extending_pair (Fin.castSucc : Fin 8 → Fin 9) f
        (Fin.castSucc_injective 8) f.injective
      calc
        _ = ∑ i,w (e i) := (Equiv.sum_comp e w).symm
        _ = (∑ i,w (f i))+w (e (Fin.last 8)) := by rw [Fin.sum_univ_castSucc]; simp only [h]
        _ ≤ _ := add_le_add le_rfl (largest _)
    have price := hessianMinor_weight hom original x supported a b minor
    norm_num at price
    linarith [dropped a,dropped b]

/-- The original Hessian is the congruence pullback of the quotient Hessian
at the image point. This allows a geometric rank exclusion in the weighted
quotient to be used on the original coordinates. -/
theorem hessian_linearPullback {k : Type} [Field k] {m n : ℕ} (L : Vec k n →ₗ[k] Vec k m)
    {G : Poly k m} (hom : G.IsHomogeneous 3) (x : Vec k n) :
    hessian (linearPullback L G) x = L.toMatrix'ᵀ * hessian G (L x) * L.toMatrix' := by
  classical
  have pair (y z : Vec k n) : y ⬝ᵥ (hessian (linearPullback L G) x) *ᵥ z =
      L y ⬝ᵥ (hessian G (L x)) *ᵥ (L z) := by
    rw [← cubicMixedPolar_hessian (homogeneous_linearPullback L hom),← cubicMixedPolar_hessian hom]
    simp only [cubicMixedPolar,polar_linearPullback,eval_linearPullback,map_zero]
  ext i j
  let a (v : Fin n) : Vec k n := Pi.single v 1
  have entry (M : Mat k n) : a i ⬝ᵥ M *ᵥ a j = M i j := by
    simp only [a,single_one_dotProduct,mulVec_single_one,Matrix.col_apply]
  rw [← entry (hessian (linearPullback L G) x),← entry (L.toMatrix'ᵀ * hessian G (L x) * L.toMatrix'),
    pair,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec _ L.toMatrix'ᵀ,Matrix.vecMul_transpose,L.toMatrix'_mulVec,L.toMatrix'_mulVec]

end DimensionGrowth
