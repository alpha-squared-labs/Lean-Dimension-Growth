/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.Curves.TopTwistFromCurveSums
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPolynomialImageFibre
import all DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPolynomialImageFibre
import all DimensionGrowth.Proofs.Fourier.TopDegreeTwists.Curves.TopTwistCurveInduction
import all DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseBounds
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! The curve input for `Claim.topDegreeTwists` can be restricted to the coordinate function
on a constructible curve with finite geometric fibres over the affine line.
The graph construction preserves the original-field sum exactly. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- A fixed coordinate projection of a constructible curve with finite
geometric fibres. The additive character is evaluated on that coordinate. -/
def TopTwistFiniteCurveProjection : Prop :=
  ∀ n b : ℕ, ∃ (C : ℝ) (p₀ : ℕ), 0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
    ∀ S : Set (Vec (Alg k) (n+1)),complexity S b → topTwistGroundMask S → affineDim S=1 →
    (∀ a : Alg k,{x | x∈S ∧ x (Fin.last n)=a}.Finite) → ∀ (ψ : AddChar k ℂ),ψ≠1 →
    ‖topTwistMaskedSum S (X (Fin.last n)) ψ‖≤C*Real.sqrt (residueSize k)

private theorem chartImage_dim {K : Type} [Field K] {m n : ℕ} (S : Set (Vec K m))
    (J : Fin n → Poly K m) : affineDim (topTwistChartMap J '' S)≤affineDim S := by
  have sub : topTwistChartMap J '' S⊆parametrizedImage (a:=0) S J := by
    rintro _ ⟨x,hx,rfl⟩
    have read : Fin.append x (0 : Vec K 0)=x := funext (Fin.append_left x 0)
    exact ⟨x,hx,0,by rw [read];rfl⟩
  exact (affineDim_mono sub).trans ((parametrizedImage_dimension (a:=0) S J).trans_eq (by simp))

private def graphChart {K : Type} [Field K] {n : ℕ} (P : Poly K n) : Fin (n+1) → Poly K n :=
  Fin.append X (fun _ : Fin 1 ↦ P)

private theorem graphChart_value {k : Type} [Field k] {n : ℕ} (P : Poly k n) (x : Vec (Alg k) n) :
    topTwistChartMap (geometric ∘ graphChart P) x=Fin.append x (fun _ : Fin 1 ↦ eval x (geometric P)) := by
  funext i
  cases i using Fin.addCases <;> simp [topTwistChartMap,graphChart,geometric,-Fin.natAdd_eq_addNat]

private theorem scalar_of_finiteCurve (project : TopTwistFiniteCurveProjection) (n b : ℕ) :
    TopTwistScalarSaving n b 0 := by
  obtain ⟨B,complex⟩ := polynomialGraph_complexity n b b
  obtain ⟨C,p,cp,work⟩ := project n B
  refine ⟨C,p,cp,?_⟩
  intro k _ _ large S P cs stable deg dim levels ψ nt
  let G := functionGraph S (fun x ↦ eval x (geometric P))
  let J := graphChart P
  let j := topTwistChartMap (geometric ∘ J)
  have fj (t : Vec (Alg k) n) : front (j t)=t := by
    change front (topTwistChartMap (geometric ∘ graphChart P) t)=_
    rw [graphChart_value]
    exact funext (Fin.append_left _ _)
  have lj (t : Vec (Alg k) n) : j t (Fin.last n)=eval t (geometric P) := by
    change topTwistChartMap (geometric ∘ graphChart P) t (Fin.last n)=_
    rw [graphChart_value]
    exact Fin.append_right t _ 0
  have inG (t : Vec (Alg k) n) : j t∈G ↔ t∈S := by
    change (front (j t)∈S ∧ j t (Fin.last n)=eval (front (j t)) (geometric P)) ↔ _
    simp only [fj,lj,eq_self,and_true]
  have recov (v : Vec (Alg k) (n+1)) (hv : v∈G) : j (front v)=v := by
    have val : v (Fin.last n)=eval (front v) (geometric P) := hv.2
    rw [show j (front v)=Fin.append (front v) (fun _ : Fin 1 ↦ eval (front v) (geometric P)) from graphChart_value ..,←val]
    funext i
    cases i using Fin.addCases with
    | left i => exact Fin.append_left _ _ i
    | right i => have h : i=0 := Subsingleton.elim ..;subst i;exact Fin.append_right _ _ 0
  have Gimage : j '' S=G := Set.Subset.antisymm (by rintro _ ⟨t,ht,rfl⟩;exact (inG t).mpr ht)
    (fun v hv ↦ ⟨front v,hv.1,recov v hv⟩)
  have Simage : topTwistChartMap (fun i : Fin n ↦ (X (i.castAdd 1) : Poly (Alg k) (n+1))) '' G=S := by
    have eq : topTwistChartMap (fun i : Fin n ↦ (X (i.castAdd 1) : Poly (Alg k) (n+1)))=front :=
      funext fun v ↦ funext fun i ↦ eval_X _
    rw [eq]
    exact Set.Subset.antisymm (by rintro _ ⟨v,hv,rfl⟩;exact hv.1) (fun t ht ↦ ⟨j t,(inG t).mpr ht,fj t⟩)
  have dg : affineDim G=1 := by
    have up := chartImage_dim S (geometric ∘ J)
    have lo := chartImage_dim G (fun i : Fin n ↦ (X (i.castAdd 1) : Poly (Alg k) (n+1)))
    rw [Simage] at lo
    change affineDim (j '' S)≤affineDim S at up
    rw [Gimage] at up
    exact (up.antisymm lo).trans dim
  have sg : topTwistGroundMask G := by
    intro σ v
    have fr : front (extendVec σ.toRingHom v)=extendVec σ.toRingHom (front v) := rfl
    change (front (extendVec σ.toRingHom v)∈S ∧ σ (v (Fin.last n))=eval (front (extendVec σ.toRingHom v)) (geometric P)) ↔
      (front v∈S ∧ v (Fin.last n)=eval (front v) (geometric P))
    rw [fr,stable,eval_geometric_conjugate,σ.injective.eq_iff]
  have finite (a : Alg k) : {x | x∈G ∧ x (Fin.last n)=a}.Finite := by
    let Y := {t | t∈S ∧ eval t (geometric P)=a}
    have ds : dimAtMost Y 0 := dropDimension Y ((affineDim_mono (show Y⊆S from fun _ h ↦ h.1)).trans_eq dim) (levels a)
    apply ((fourPolar_finite_of_dimZero Y ds).image j).subset
    rintro v ⟨vg,va⟩
    exact ⟨front v,⟨vg.1,vg.2.symm.trans va⟩,recov v vg⟩
  have bound := work k large G (complex (Alg k) S (geometric P) cs ((Finset.sup_mono (support_map_subset _ _)).trans deg)) sg dg finite ψ nt
  have chart : TopTwistPolynomialChart G J := by
    intro v hv
    exact ⟨front v,recov v hv,fun t eq ↦ (fj t).symm.trans (congrArg front eq)⟩
  have sum := param_sum G J chart (X (Fin.last n)) ψ
  have pre : topTwistChartMap (geometric ∘ J) ⁻¹' G=S := Set.ext inG
  have last : J (Fin.last n)=P := Fin.append_right _ _ 0
  rw [pre,aeval_X,last] at sum
  change ‖phaseSum ψ _ _‖≤_ at bound
  rw [sum] at bound
  simpa only [topTwistMaskedSum,pow_zero,one_mul] using bound

theorem topTwist_curveSums_iff_finiteProjection :
    (∀ n b,TopTwistScalarSaving n b 0) ↔ TopTwistFiniteCurveProjection := by
  constructor
  · intro curves n b
    obtain ⟨C,p,cp,work⟩ := curves (n+1) (max b 1)
    refine ⟨C,p,cp,?_⟩
    intro k _ _ large S cs stable dim finite ψ nt
    have levels (a : Alg k) : affineDim {x | x∈S ∧ eval x (geometric (X (Fin.last n) : Poly k (n+1)))=a}≠(0+1:ℕ) := by
      intro eq
      simp only [geometric,map_X,eval_X] at eq
      have cap := affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (finite a))
      rw [eq] at cap
      exact (by decide : ¬(1:ℕ)≤0) (by exact_mod_cast cap)
    have est := work k large S (X (Fin.last n)) (cs.enlarge (le_max_left ..)) stable
      (by simp) dim levels ψ nt
    simpa only [pow_zero,one_mul] using est
  exact scalar_of_finiteCurve

/-- The precise one-coordinate finite-fibre curve estimate implies all of `Claim.topDegreeTwists`. -/
theorem topDegreeTwists_of_finiteCurveProjection (project : TopTwistFiniteCurveProjection) :
    Claim.topDegreeTwists := topDegreeTwists_of_curveSums (topTwist_curveSums_iff_finiteProjection.mpr project)

end DimensionGrowth
