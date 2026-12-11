/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightScaleEndpoints
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayTangentSum
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRootLines
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixPencilRadicalRanks

/-! Free-scale sums at a singular direction of the regular binary
pencil. Keep both determinant conditions in the original two normal
coordinates and apply the quartic ratio estimate on this same finite field. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.Pencil
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

omit [Fintype k] in
private theorem rayDeterminant (P : Pencil k m) (reg : P.regular) (q p : Vec k 2)
    (apart : q 0*p 1-q 1*p 0≠0) : ∃ D : Poly k 2,D.IsHomogeneous m ∧ D≠0 ∧
      ∀ x y : k,eval ![x,y] D=(P.matrix (x • q+y • p)).det := by
  let L : Vec k 2 →ₗ[k] Vec k 2 := LinearMap.pi fun i ↦ dotProductEquiv k (Fin 2) ![q i,p i]
  let D := linearPullback L (pencilPolynomial P).det
  have val (x y : k) : eval ![x,y] D=(P.matrix (x • q+y • p)).det := by
    rw [eval_linearPullback,SixRegular.memberDeterminant_eval]
    congr 2
    funext i
    change (![q i,p i] : Vec k 2) ⬝ᵥ ![x,y] = _
    simp [dotProduct,Fin.sum_univ_two,mul_comm]
  refine ⟨D,homogeneous_linearPullback L (SixRegular.memberDeterminant_homogeneous P),?_,val⟩
  obtain ⟨s,unit⟩ := reg
  obtain ⟨x,y,rfl⟩ := Pencil.parameterCoordinates q p apart s
  exact fun zero ↦ unit (by rw [←val,zero,map_zero])

theorem singularRay_scaleRows (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (P : Pencil k m) (reg : P.regular) (q p : Vec k 2) (apart : q 0*p 1-q 1*p 0≠0)
    (U c a d l : k) (nu : U≠0) :
    let R := (P.matrix q).rank
    let S := movingEightScalePairSum ψ U c a d l (fun s ↦ (quadraticChar k s : ℂ)^R)
      (fun r x ↦ rayEndpointPair P p r (x • q))
    (c≠0 ∨ a≠0 ∨ l≠0 ∨ d≠0 ∨ Odd R → ‖S‖≤residueSize k*((2*m+6:ℕ)+3*Real.sqrt (residueSize k))) ∧
    (c=0 → a=0 → l=0 → d=0 → Even R → ‖S-(Fintype.card k:ℂ)*(Fintype.card k-1)‖≤residueSize k*(2*m+6:ℕ)) := by
  obtain ⟨D,hom,nd,val⟩ := rayDeterminant P reg q p apart
  obtain ⟨J,degree,form,_⟩ := binaryForm_univariate D hom
  have nj : J≠0 := by rintro rfl; exact nd (by simpa using form.symm)
  apply movingEight_scaleRatioRows ψ nt odd U c a d l nu _ _ (2*m+6)
  intro s ns
  let keep : k → k → Prop := fun r x ↦ rayEndpointPair P p r (x • q)
  have eq : movingScaleExcluded U keep s=movingScaleExcluded U (movingEightScaleEndpoints J U 0 0 1) s := by
    ext r
    simp only [movingScaleExcluded,mem_filter,mem_univ,true_and]
    apply not_congr
    apply and_congr_right
    intro nr
    apply and_congr_right
    intro one
    let x := s*(r*(1-r))/U
    have low : (![x,-r] : Vec k 2) 1≠0 := neg_ne_zero.mpr nr
    have high : (![x,1-r] : Vec k 2) 1≠0 := sub_ne_zero.mpr one.symm
    change (ZeroCentre.regularMember P (x • q-r • p) ∧ ZeroCentre.regularMember P (x • q+(1-r) • p)) ↔ _
    have subvec : x • q-r • p=x • q+(-r) • p := by rw [neg_smul,sub_eq_add_neg]
    simp only [ZeroCentre.regularMember,subvec,←val,←form,
      Polynomial.eval_homogenize degree _ low,Polynomial.eval_homogenize degree _ high,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,div_neg,mul_ne_zero_iff]
    simp [movingEightScaleEndpoints,x,nr,sub_ne_zero.mpr one.symm,neg_div]
  rw [show movingScaleExcluded U _ s=movingScaleExcluded U keep s from rfl,eq]
  exact (movingEight_scaleEndpoints_card J nj U 0 0 1 nu (Or.inr (Or.inl one_ne_zero)) s ns).trans (by omega)

end DimensionGrowth.Pencil
