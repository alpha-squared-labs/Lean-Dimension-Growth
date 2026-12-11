/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayScalars
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightScaleEndpoints
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.EffectiveCoordinateSection
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixPencilRadicalRanks
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen

/-! The simultaneous endpoint mask excludes boundedly many ratios on
each nonzero reciprocal-scale fibre, including rays of maximal rank on
which all common-radical outputs vanish. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MaskedRay
variable {k : Type} [Field k] {N m : ℕ}

@[expose] def rayDivisor (M : EndpointOpen k) (e : ℕ) : Prop := ∃ D : Poly k 2,
  D.IsHomogeneous e ∧ D≠0 ∧ ∀ v,eval v D≠0 → M.test v

private theorem transverseForm (M : EndpointOpen k) (div : rayDivisor M m) (q p : Vec k 2)
    (apart : q 0*p 1-q 1*p 0≠0) : ∃ D : Poly k 2,
    D.IsHomogeneous m ∧ D≠0 ∧ ∀ x y : k,eval ![x,y] D≠0 → M.test (x • q+y • p) := by
  obtain ⟨G,hom,nz,cut⟩ := div
  let L : Vec k 2 →ₗ[k] Vec k 2 := LinearMap.pi fun i ↦ dotProductEquiv k (Fin 2) ![q i,p i]
  have val (x y : k) : L ![x,y]=x • q+y • p := by
    funext i
    change (![q i,p i] : Vec k 2) ⬝ᵥ ![x,y]=_
    simp [dotProduct,Fin.sum_univ_two,mul_comm]
  have onto : Function.Surjective L := by
    intro t
    obtain ⟨x,y,eq⟩ := Pencil.parameterCoordinates q p apart t
    exact ⟨![x,y],(val x y).trans eq.symm⟩
  obtain ⟨R,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have idG (A : Poly k 2) : linearPullback (LinearMap.id : Vec k 2 →ₗ[k] _) A=A := by
    have axis (i : Fin 2) : linearPullback (LinearMap.id : Vec k 2 →ₗ[k] _) (X i)=X i := by
      simp [linearPullback,linForm,LinearMap.toMatrix'_apply,Pi.single_apply,ite_mul]
    induction A using MvPolynomial.induction_on with
    | C r => simp [linearPullback]
    | add f g hf hg => rw [map_add,hf,hg]
    | mul_X f i hf => rw [map_mul,hf,axis]
  refine ⟨linearPullback L G,homogeneous_linearPullback L hom,fun gone ↦ nz ?_,fun x y live ↦ cut _ ?_⟩
  · rw [←idG G,←right,linearPullback_comp_apply,gone,map_zero]
  · rwa [eval_linearPullback,val] at live

theorem rayScaleExcluded [Fintype k] (M : EndpointOpen k) (div : rayDivisor M m) (q p : Vec k 2)
    (apart : q 0*p 1-q 1*p 0≠0) (u s : k) (nu : u≠0) (ns : s≠0) :
    (movingScaleExcluded u (fun r x ↦ rayEnds M p r (x • q)) s).card≤2*m+6 := by
  obtain ⟨D,hom,nd,cut⟩ := transverseForm M div q p apart
  obtain ⟨J,degree,form,_⟩ := binaryForm_univariate D hom
  have nj : J≠0 := by rintro rfl;exact nd (by simpa using form.symm)
  apply (card_le_card (t:=movingScaleExcluded u (movingEightScaleEndpoints J u 0 0 1) s) ?_).trans
    ((movingEight_scaleEndpoints_card J nj u 0 0 1 nu (Or.inr (Or.inl one_ne_zero)) s ns).trans (by omega))
  intro r bad
  simp only [movingScaleExcluded,mem_filter,mem_univ,true_and] at bad ⊢
  rintro ⟨nr,no,openEnds⟩
  let x := s*(r*(1-r))/u
  have low : (![x,-r] : Vec k 2) 1≠0 := neg_ne_zero.mpr nr
  have high : (![x,1-r] : Vec k 2) 1≠0 := sub_ne_zero.mpr no.symm
  change movingEightScaleEndpoints J u 0 0 1 r x at openEnds
  apply bad ⟨nr,no,?_⟩
  change M.test (x • q-r • p) ∧ M.test (x • q+(1-r) • p)
  rw [sub_eq_add_neg,←neg_smul]
  refine ⟨cut _ _ ?_,cut _ _ ?_⟩
  · rw [←form,Polynomial.eval_homogenize degree _ low]
    simpa [div_neg,neg_div,mul_ne_zero_iff,nr] using
      (mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr nr)) openEnds.1 :
        (-r)^m*J.eval (-x/r)≠0)
  · rw [←form,Polynomial.eval_homogenize degree _ high]
    exact mul_ne_zero openEnds.2.1 (pow_ne_zero m high)

end DimensionGrowth.MaskedRay
