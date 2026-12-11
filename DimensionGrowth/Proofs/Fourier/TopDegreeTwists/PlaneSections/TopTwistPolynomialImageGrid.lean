/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistFullDimensionalFibre
import all DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistFullDimensionalFibre
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointDiagonal
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Original-field parametrization of polynomial-image fibres of `Claim.topDegreeTwists`.
A geometrically unique parameter of a rational point is rational. The
constructible mask pulls back with bounded degree on the parameter space. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- Evaluation in every coordinate of a polynomial parametrization. -/
def topTwistChartMap {k : Type} [Field k] {e n : ℕ} (J : Fin n → Poly k e)
    (t : Vec k e) : Vec k n := fun i ↦ eval t (J i)

private theorem chart_eval {k : Type} [Field k] {e n : ℕ} (J : Fin n → Poly k e)
    (P : Poly k n) (t : Vec k e) : eval t (aeval J P)=eval (topTwistChartMap J t) P := by
  change aeval (R:=k) t (aeval J P)=_
  rw [comp_aeval_apply,aeval_eq_eval]
  rfl

theorem topTwistChart_preimageComplexity {k : Type} [Field k] {e n b D : ℕ}
    (J : Fin n → Poly k e) (degrees : ∀ i,(J i).totalDegree≤D)
    {S : Set (Vec k n)} (cx : complexity S b) : complexity (topTwistChartMap J ⁻¹' S) (e+b+b*D) := by
  obtain ⟨_,parts,len,bounds,rfl⟩ := cx
  let pull (U : Chart k n) : Chart k e := ⟨U.equations.map (aeval J),U.inequations.map (aeval J)⟩
  refine ⟨by omega,parts.map pull,by simpa using (show parts.length≤e+b+b*D by omega),?_,?_⟩
  · intro V hv
    obtain ⟨U,hu,rfl⟩ := List.mem_map.mp hv
    refine ⟨by simpa [pull] using (show U.equations.length+U.inequations.length≤e+b+b*D by have := (bounds U hu).1; omega),?_⟩
    intro g hg
    obtain ⟨P,mem,rfl⟩ : ∃ P∈U.equations++U.inequations,aeval J P=g := by
      simpa only [pull,←List.map_append,List.mem_map] using hg
    exact (totalDegree_aeval_le (D:=D) P (fun i _ ↦ degrees i)).trans
      ((Nat.mul_le_mul_right _ ((bounds U hu).2 P mem)).trans (Nat.le_add_left ..))
  · ext x
    have coeff : (eval x).comp C = RingHom.id k := RingHom.ext fun r ↦ eval_C r
    simp [pull,Chart.carrier,coeff]
    rfl

private theorem chart_map_apply {k E : Type} [Field k] [Field E] {e n : ℕ} (f : k →+* E)
    (J : Fin n → Poly k e) (u : Vec k e) :
    topTwistChartMap (fun i ↦ map f (J i)) (extendVec f u)=extendVec f (topTwistChartMap J u) :=
  funext fun i ↦ (MvPolynomial.map_eval f u (J i)).symm

/-- A geometrically unique preimage on a ground-field polynomial chart
of an original rational point belongs to the original field. -/
theorem topTwistChart_parameterDescent {k : Type} [Field k] [Fintype k] {e n : ℕ}
    (J : Fin n → Poly k e) (x : Vec k n) (u : Vec (Alg k) e)
    (value : topTwistChartMap (geometric ∘ J) u = extendVec (algebraMap k (Alg k)) x)
    (uniq : ∀ v,topTwistChartMap (geometric ∘ J) v=extendVec (algebraMap k (Alg k)) x → v=u) :
    ∃ t : Vec k e,extendVec (algebraMap k (Alg k)) t=u ∧ topTwistChartMap J t=x := by
  let f := FiniteField.frobeniusAlgHom k (Alg k)
  have fixed (i : Fin n) : map f.toRingHom (geometric (J i)) = geometric (J i) := by
    simp only [geometric,map_map]
    exact congrArg (fun φ : k →+* Alg k ↦ map φ (J i)) (RingHom.ext f.commutes)
  have frob : extendVec f.toRingHom u=u := by
    apply uniq
    have eq := chart_map_apply f.toRingHom (geometric ∘ J) u
    rw [show (fun i ↦ map f.toRingHom ((geometric ∘ J) i)) = geometric ∘ J from funext fixed,value] at eq
    exact eq.trans (funext fun i ↦ f.commutes (x i))
  have rational (i : Fin e) : ∃ t : k,algebraMap k (Alg k) t=u i := by
    apply (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (K:=k) (u i)).mp
    simpa [f,extendVec,FiniteField.frobeniusAlgHom_apply,Nat.card_eq_fintype_card] using congrFun frob i
  choose t ht using rational
  have ht' : extendVec (algebraMap k (Alg k)) t = u := funext ht
  refine ⟨t,ht',?_⟩
  have eq := (chart_map_apply (algebraMap k (Alg k)) J t).symm
  rw [ht'] at eq
  exact funext fun i ↦ (algebraMap k (Alg k)).injective (congrFun (eq.trans value) i)

/-- The uniform half saving for an arbitrary ground-field polynomial on
a full-dimensional bounded constructible mask of the parameter space. -/
theorem topTwist_maskedPolynomialSaving (e b D : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ (k : Type) [Field k] [Fintype k], D<ringChar k → ∀ (S : Set (Vec (Alg k) (e+1))),
      complexity S b → affineDim S=(e+1:ℕ) → ∀ (P : Poly k (e+1)), 0<P.totalDegree →
      P.totalDegree≤D → ∀ (ψ : AddChar k ℂ), ψ≠1 →
        ‖phaseSum ψ {x | geomGrid S x} (fun x ↦ eval x P)‖ ≤ C*residueSize k^(((e+1:ℕ):ℝ)-1/2) := by
  obtain ⟨d,compl⟩ := constructibleComplement_bound (e+1) b
  obtain ⟨c,grid⟩ := finiteFieldConstructible_count d (e+1)
  refine ⟨D+|c|+1,by positivity,?_⟩
  intro k _ _ big S cx dim P dp deg ψ nt
  let U : Set (Vec k (e+1)) := {x | geomGrid S x}
  let q := residueSize k
  let scale := q^(((e+1:ℕ):ℝ)-1/2)
  have qo : 1≤q := Nat.one_le_cast.mpr Fintype.card_pos
  have sp : 0≤scale := Real.rpow_nonneg (by linarith) _
  have low : q^e≤scale := by
    rw [←Real.rpow_natCast q e]
    apply Real.rpow_le_rpow_of_exponent_le qo
    push_cast; linarith
  let h (x : Vec k (e+1)) := eval x P
  have error : ‖phaseSum ψ Uᶜ h‖≤|c| * scale :=
    (endpointPhaseSum_le_card ..).trans ((grid k Sᶜ e (compl _ S cx) (fullMask_complement cx dim)).2.trans
      ((mul_le_mul_of_nonneg_right (le_abs_self c) (pow_nonneg (by linarith) _)).trans
        (mul_le_mul_of_nonneg_left low (abs_nonneg c))))
  have main : ‖phaseSum ψ Set.univ h‖≤D*scale := (topTwist_fullGridPolynomial P dp (deg.trans_lt big) ψ nt).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le _ _).trans deg) sp)
  have split : phaseSum ψ U h+phaseSum ψ Uᶜ h=phaseSum ψ Set.univ h := by
    simp only [phaseSum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x∈U <;> simp [hx]
  change ‖phaseSum ψ U h‖≤(D+|c|+1)*scale
  rw [eq_sub_of_add_eq split]
  exact (norm_sub_le ..).trans ((add_le_add main error).trans (by nlinarith))

end DimensionGrowth
