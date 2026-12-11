/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPolynomialImageGrid
import all DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPolynomialImageGrid
import all DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistFullDimensionalFibre
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import TauCeti.Algebra.MvPolynomial.Degrees

/-! The exact `Claim.topDegreeTwists` numerical row for polynomial images. The parameter map
need only have a unique geometric preimage over points of the geometric
mask. In particular no smoothness of the image or regular inverse is used. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- A ground-field polynomial map gives a unique geometric parameter
at each point of the given geometric fibre. -/
def TopTwistPolynomialChart {k : Type} [Field k] {e n : ℕ}
    (S : Set (Vec (Alg k) n)) (J : Fin n → Poly k e) : Prop :=
  ∀ x∈S,∃! t,topTwistChartMap (geometric ∘ J) t=x

private theorem param_sum {k : Type} [Field k] [Fintype k] {e n : ℕ}
    (S : Set (Vec (Alg k) n)) (J : Fin n → Poly k e) (param : TopTwistPolynomialChart S J)
    (P : Poly k n) (ψ : AddChar k ℂ) :
    phaseSum ψ {x | geomGrid S x} (fun x ↦ eval x P) =
    phaseSum ψ {t | geomGrid (topTwistChartMap (geometric ∘ J) ⁻¹' S) t} (fun t ↦ eval t (aeval J P)) := by
  let ι := algebraMap k (Alg k)
  have mapped (t : Vec k e) : topTwistChartMap (geometric ∘ J) (extendVec ι t)=extendVec ι (topTwistChartMap J t) :=
    chart_map_apply ι J t
  have on (t : Vec k e) : geomGrid (topTwistChartMap (geometric ∘ J) ⁻¹' S) t ↔ geomGrid S (topTwistChartMap J t) := by
    change topTwistChartMap (geometric ∘ J) (extendVec ι t)∈S ↔ extendVec ι (topTwistChartMap J t)∈S
    rw [mapped]
  symm
  simp only [phaseSum,←Finset.sum_filter]
  apply Finset.sum_bij (fun t _ ↦ topTwistChartMap J t)
  · intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(on t).mp (Finset.mem_filter.mp ht).2⟩
  · intro t ht s _ same
    obtain ⟨v,_,unique⟩ := param _ ((on t).mp (Finset.mem_filter.mp ht).2)
    have h₁ := unique _ (mapped t)
    have h₂ := unique _ ((mapped s).trans (congrArg (extendVec ι) same.symm))
    exact funext fun i ↦ ι.injective (congrFun (h₁.trans h₂.symm) i)
  · intro x hx
    obtain ⟨u,hit,unique⟩ := param _ (Finset.mem_filter.mp hx).2
    obtain ⟨t,_,eq⟩ := topTwistChart_parameterDescent J x u hit unique
    exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(on t).mpr (eq ▸ (Finset.mem_filter.mp hx).2)⟩,eq⟩
  · intro t _
    exact congrArg ψ (chart_eval J P t)

private theorem param_geo {k : Type} [Field k] {e n : ℕ} (J : Fin n → Poly k e)
    (P : Poly k n) (t : Vec (Alg k) e) :
    eval t (geometric (aeval J P))=eval (topTwistChartMap (geometric ∘ J) t) (geometric P) := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp [geometric]
  | add A B h i => simpa only [geometric,map_add] using congrArg₂ (·+·) h i
  | mul_X A i h =>
    change eval t (map _ (aeval J (A*X i)))=eval _ (map _ (A*X i))
    simp only [map_mul,aeval_X,map_X,eval_X]
    exact congrArg₂ (·*·) h rfl

/-- The generic `Claim.topDegreeTwists` row on every positive-dimensional polynomially
parametrized fibre of bounded degree. In dimension one this includes
affine rational curves with singular image and arbitrary bounded
polynomial phases on the original coordinates. -/
theorem topTwist_polynomialImageSaving (b D : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (k : Type) [Field k] [Fintype k], b*D<ringChar k →
    ∀ (p n m e : ℕ) (T : Twists k p n m) (ψ : AddChar k ℂ), ψ≠1 → T.unit=1 → T.size b →
    ∀ (z : Vec k p) (w : Vec k m), let ι := algebraMap k (Alg k)
      let z' := extendVec ι z
      affineDim (T.domain z')=(e+1:ℕ) → extendVec ι w∉T.levelExceptions (e+1) z' →
      ∀ J : Fin n → Poly k (e+1), (∀ i,(J i).totalDegree≤D) → TopTwistPolynomialChart (T.domain z') J →
      ‖extensionSum T.family (Algebra.ofId k (Alg k)) ψ (Fin.append z w)‖ ≤
        C*residueSize k^(((e+1:ℕ):ℝ)-1/2) := by
  choose c pos est using fun e ↦ topTwist_maskedPolynomialSaving e (e+1+b+b*D) (b*D)
  let C := 1+∑ i∈Finset.range (b+1),c i
  have nn (i : ℕ) := (pos i).le
  have total := Finset.sum_nonneg (s:=Finset.range (b+1)) (fun i _ ↦ nn i)
  refine ⟨C,by dsimp only [C]; linarith,?_⟩
  intro k _ _ large p n m e T ψ nt unit size z w ι z' dim out J degrees param
  let X := T.domain z'
  let G := geometric ∘ J
  let U := topTwistChartMap G ⁻¹' X
  let P := groundPhase T z w
  let R := aeval J P
  let w' := extendVec ι w
  have cx := T.baseFibre_complexity size z'
  have upper := (affineDim_mono (Set.subset_univ X)).trans_eq (affineDim_univ n)
  rw [show affineDim X=↑(e+1) from dim] at upper
  have arity : e+1≤n := by exact_mod_cast upper
  have cu : complexity U (e+1+b+b*D) := topTwistChart_preimageComplexity G (fun i ↦
    (Finset.sup_mono (support_map_subset _ _)).trans (degrees i)) cx
  have image : X⊆parametrizedImage (a:=0) U G := by
    intro x hx
    obtain ⟨s,eq,_⟩ := param x hx
    have fixed : Fin.append s (0 : Vec (Alg k) 0)=s := funext (Fin.append_left s 0)
    exact ⟨s,(show topTwistChartMap G s∈X from eq ▸ hx),0,by rw [fixed];exact eq⟩
  have du : affineDim U=↑(e+1) := by
    apply le_antisymm ((affineDim_mono (Set.subset_univ U)).trans_eq (affineDim_univ (e+1)))
    have d := (affineDim_mono image).trans (parametrizedImage_dimension (a:=0) U G)
    simpa only [Nat.cast_zero,add_zero,show affineDim X=↑(e+1) from dim] using d
  have geo (x : Vec (Alg k) n) : eval x (geometric P)=
      eval (Fin.append z' x) (geometric T.phase)+dot w' (T.D z' x) := groundPhase_eval T z w ι x
  have deg : R.totalDegree≤b*D := (totalDegree_aeval_le (D:=D) P (fun i _ ↦ degrees i)).trans
    (Nat.mul_le_mul_right _ (groundPhase_degree T size z w))
  have nonconst : 0<R.totalDegree := by
    by_contra! low
    have const := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero low)
    apply out
    change ∃ a,affineDim {x | x∈T.family.domain (Fin.append z' w') ∧ T.family.value (Fin.append z' w') x=a}=_
    refine ⟨ι (R.coeff 0),?_⟩
    convert dim using 2
    ext x
    have hz : front (Fin.append z' w')=z' := funext (Fin.append_left z' w')
    have hw : back (Fin.append z' w')=w' := funext (Fin.append_right z' w')
    simp only [Twists.family,hz,hw,Set.mem_ofPred_eq,and_iff_left_iff_imp]
    intro hx
    obtain ⟨s,eq,_⟩ := param x hx
    have h := (geo x).symm.trans ((eq ▸ param_geo J P s).symm)
    change _=eval s (geometric R) at h
    rw [const] at h
    exact h.trans (by simp [geometric,ι])
  have read (x : Vec k n) : eval x P=eval (Fin.append z x) T.phase +
      dot w (fun i ↦ eval (Fin.append z x) (T.outputs i)) := by simpa [P] using groundPhase_eval T z w (RingHom.id k) x
  rw [polynomialTwists_trace T unit]
  simp_rw [←read]
  rw [param_sum X J param P ψ]
  have cb : c e≤C :=
    (Finset.single_le_sum (fun i _ ↦ nn i) (show e∈Finset.range (b+1) from Finset.mem_range.mpr
      (by have := cx.1;omega))).trans (le_add_of_nonneg_left zero_le_one)
  exact (est e k large U cu du R nonconst deg ψ nt).trans
    (mul_le_mul_of_nonneg_right cb (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end DimensionGrowth
