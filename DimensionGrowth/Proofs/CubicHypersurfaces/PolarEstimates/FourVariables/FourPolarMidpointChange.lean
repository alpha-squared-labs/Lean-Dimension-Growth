/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointDisplacementScaling
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointExceptionalDirections
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointDisplacementScaling
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointExceptionalDirections
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicPhase
import Mathlib.Algebra.MvPolynomial.Funext

/-! Write the smooth midpoint complete intersection in the original
endpoint coordinates, by a linear translation in homogeneous space.
The resulting pair commutes with extension of the coefficient field. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth

/-- Translate the affine chart by u, leaving every point at infinity fixed. -/
def polarHomogeneousTranslation {k : Type} [Field k] {n : ℕ} (u : Vec k n) :
    Vec k (n+1) →ₗ[k] Vec k (n+1) :=
  LinearMap.id + (LinearMap.proj (Fin.last n)).smulRight (Fin.snoc (α:=fun _ ↦ k) u 0)

theorem polarHomogeneousTranslation_snoc {k : Type} [Field k] {n : ℕ} (u x : Vec k n) (t : k) :
    polarHomogeneousTranslation u (Fin.snoc x t)=Fin.snoc (x+t • u) t := by
  funext i
  cases i using Fin.lastCases <;> simp [polarHomogeneousTranslation]

private theorem polarHomogeneousTranslation_neg {k : Type} [Field k] {n : ℕ} (u : Vec k n) (x : Vec k (n+1)) :
    polarHomogeneousTranslation (-u) (polarHomogeneousTranslation u x)=x := by
  obtain ⟨⟨t,y⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (n+1) ↦ k)).surjective x
  change polarHomogeneousTranslation (-u) (polarHomogeneousTranslation u (Fin.snoc y t))=Fin.snoc y t
  rw [polarHomogeneousTranslation_snoc,polarHomogeneousTranslation_snoc,smul_neg,add_neg_cancel_right]

private theorem homogeneousTranslation_singular {k : Type} [Field k] [Infinite k] {n r d : ℕ}
    (u : Vec k n) (P : Fin r → Poly k (n+1)) (size : dimAtMost (singularCI P) d) :
    dimAtMost (singularCI (fun i ↦ linearPullback (polarHomogeneousTranslation u) (P i))) d := by
  let L := polarHomogeneousTranslation u
  let V := polarHomogeneousTranslation (-u)
  let Q (i) := linearPullback L (P i)
  have inverse (x) : V (L x)=x := polarHomogeneousTranslation_neg u x
  have reverse (x) : L (V x)=x := by simpa only [neg_neg] using polarHomogeneousTranslation_neg (-u) x
  have equations : (fun i ↦ linearPullback V (Q i))=P := by
    funext i
    apply MvPolynomial.funext
    intro y
    rw [eval_linearPullback,show Q i=linearPullback L (P i) from rfl,eval_linearPullback,reverse]
  have maps : Set.MapsTo L (singularCI Q) (singularCI P) := by
    intro y hy
    have pull := singularCI_pullback_mem Q V (L y) (by rwa [inverse])
    rwa [equations] at pull
  exact dimAtMost_of_affineDim_le _ ((linearImage_dimension_le _ _ L V maps (fun x _ ↦ inverse x)).trans
    (affineDim_le_of_dimAtMost size))

/-- The midpoint quadrics and cubics expressed in coordinates where the
two endpoints are x and x+h in the affine chart. -/
def fourPolarEndpointModel {k : Type} [Field k] {n : ℕ} (F : Poly k n) (h : Vec k n) (i : Fin 2) : Poly k (n+1) :=
  linearPullback (polarHomogeneousTranslation ((2:k)⁻¹ • h)) (midpoint F h i)

theorem fourPolarEndpointModel_homogeneous {k : Type} [Field k] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (h : Vec k n) (i : Fin 2) :
    (fourPolarEndpointModel F h i).IsHomogeneous ((i.val+1)+1) :=
  homogeneous_linearPullback _ (midpoint_degree hom h i)

theorem fourPolarEndpointModel_singular {k : Type} [Field k] [Infinite k] {n d : ℕ} (F : Poly k n)
    (h : Vec k n) (size : dimAtMost (singularCI (midpoint F h)) d) :
    dimAtMost (singularCI (fourPolarEndpointModel F h)) d :=
  homogeneousTranslation_singular _ _ size

theorem fourPolarEndpointModel_map {k E : Type} [Field k] [Field E] {n : ℕ} (φ : k →+* E)
    (F : Poly k n) (h : Vec k n) (i : Fin 2) :
    map φ (fourPolarEndpointModel F h i)=fourPolarEndpointModel (map φ F) (φ ∘ h) i := by
  have coeff : map φ (midpoint F h i)=midpoint (map φ F) (φ ∘ h) i := by
    have four : φ (4:k)=4 := map_ofNat ..
    fin_cases i <;> simp [midpoint,polar,smul_eq_C_mul,linForm,map_rename,map_eval,pderiv_map,map_div₀,four]
  rw [fourPolarEndpointModel,linearPullback_baseChange,coeff,fourPolarEndpointModel]
  apply congrArg (fun L ↦ linearPullback L (midpoint (map φ F) (φ ∘ h) i))
  apply LinearMap.toMatrix'.injective
  rw [Matrix.toMatrix'_mulVecLin]
  ext j l
  change φ (polarHomogeneousTranslation ((2:k)⁻¹ • h) (Pi.single l 1) j)=
    polarHomogeneousTranslation ((2:E)⁻¹ • (φ ∘ h)) (Pi.single l 1) j
  by_cases last : Fin.last n=l <;> cases j using Fin.lastCases <;>
    simp [polarHomogeneousTranslation,Pi.single_apply,apply_ite φ,last,map_ofNat]
  rw [←last];simp

/-- The affine chart agrees over every field of characteristic greater
than three. The two evaluations are related by invertible scalar row
operations after moving to the midpoint. -/
theorem fourPolarEndpointModel_zeros {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) (h x : Vec k n) :
    (eval (Fin.snoc x 1) (fourPolarEndpointModel F h 0)=0 ∧
     eval (Fin.snoc x 1) (fourPolarEndpointModel F h 1)=0) ↔
      (eval x F=0 ∧ eval (x+h) F=0) := by
  let c : k := (2:k)⁻¹
  let y := x+c • h
  let a := eval (Fin.snoc y 1) (midpoint F h 0)
  let b := eval (Fin.snoc y 1) (midpoint F h 1)
  have two := NeZero.ne (2:k)
  have inv : c+c=1 := by dsimp only [c];field_simp [two];exact one_add_one_eq_two
  have square : c^2=(4:k)⁻¹ := by rw [show (4:k)=(2:k)^2 by ring,inv_pow]
  have translated (s : k) (sq : s^2=(4:k)⁻¹) : eval (y+s • h) F=b+s*a := by
    have first : Fin.snoc (α:=fun _ ↦ k) y 1 ∘ Fin.castAdd 1=y := funext fun j ↦ Fin.snoc_castSucc .. 
    have linear : eval y (linForm (fun j ↦ eval h (pderiv j F)/4))=(y ⬝ᵥ gradientAt F h)/4 := by
      simp only [linForm,map_sum,map_mul,eval_C,eval_X,dotProduct,gradientAt,Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have eq := cubicResidue_addPolars hom y (s • h)
    simp only [hom.eval_smul,eval_polar_eq_dot_gradient,cubicGradient_smul hom] at eq
    change eval (y+s • h) F=eval y F+s^3*eval h F+(s • h) ⬝ᵥ gradientAt F y+y ⬝ᵥ (s^2 • gradientAt F h) at eq
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at eq
    rw [eq]
    dsimp only [a,b,midpoint,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    simp only [map_add,map_mul,map_pow,eval_rename,first,eval_X,Fin.snoc_last,one_pow,mul_one,eval_C,linear,
      eval_polar_eq_dot_gradient]
    rw [pow_succ (n:=2),sq,show dot h (gradientAt F y)=h ⬝ᵥ gradientAt F y from rfl]
    ring
  have backward : y+(-c) • h=x := by dsimp only [y]; rw [neg_smul,add_neg_cancel_right]
  have forward : y+c • h=x+h := by dsimp only [y];rw [add_assoc,←add_smul,inv,one_smul]
  have l := translated (-c) (by rw [neg_sq,square])
  have r := translated c square
  rw [backward] at l
  rw [forward] at r
  have values (i : Fin 2) : eval (Fin.snoc x 1) (fourPolarEndpointModel F h i)=eval (Fin.snoc y 1) (midpoint F h i) := by
    rw [fourPolarEndpointModel,eval_linearPullback,polarHomogeneousTranslation_snoc,one_smul]
  rw [values,values,l,r]
  change (a=0 ∧ b=0) ↔ b+(-c)*a=0 ∧ b+c*a=0
  constructor
  · rintro ⟨qa,fb⟩;simp [qa,fb]
  · rintro ⟨ql,qr⟩
    have qa : a=0 := by linear_combination qr-ql-a*inv
    exact ⟨qa,by simpa only [qa,mul_zero,add_zero] using qr⟩

end DimensionGrowth
