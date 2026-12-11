/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
public import DimensionGrowth.Statements.FiniteModels
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
public import Mathlib.LinearAlgebra.Matrix.Dual

/-! Finite Fourier transforms in the original residue coordinates under a
surjective linear presentation. All frequencies pair with the original
vector and all masks are pulled back through the actual projection. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {m n : ℕ}

/-- The transpose with respect to the standard dot products of the actual
coordinate spaces. -/
def quotientFourierFrequency (L : Vec k n →ₗ[k] Vec k m) : Vec k m →ₗ[k] Vec k n :=
  (dotProductEquiv k (Fin n)).symm.toLinearMap.comp (L.dualMap.comp (dotProductEquiv k (Fin m)).toLinearMap)

theorem quotientFourierFrequency_dot (L : Vec k n →ₗ[k] Vec k m) (v : Vec k m) (x : Vec k n) :
    dot (quotientFourierFrequency L v) x = dot v (L x) := by
  exact DFunLike.congr_fun ((dotProductEquiv k (Fin n)).apply_symm_apply ((dotProductEquiv k (Fin m) v).comp L)) x

theorem quotientFourierFrequency_section (L : Vec k n →ₗ[k] Vec k m) (R : Vec k m →ₗ[k] Vec k n)
    (split : ∀ y, L (R y)=y) (v : Vec k m) : quotientFourierFrequency R (quotientFourierFrequency L v)=v := by
  apply (dotProductEquiv k (Fin m)).injective
  apply LinearMap.ext
  intro y
  change dot (quotientFourierFrequency R (quotientFourierFrequency L v)) y=dot v y
  rw [quotientFourierFrequency_dot,quotientFourierFrequency_dot,split]

/-- A covector is in the transpose image exactly when it kills the
actual kernel. For every linear section its restriction is the unique
quotient frequency with this pullback. -/
theorem quotientFourierFrequency_iff (L : Vec k n →ₗ[k] Vec k m) (R : Vec k m →ₗ[k] Vec k n)
    (split : ∀ y, L (R y) = y) (l : Vec k n) :
    quotientFourierFrequency L (quotientFourierFrequency R l) = l ↔ ∀ v ∈ L.ker, dot l v = 0 := by
  constructor
  · intro eq v hv
    rw [←eq,quotientFourierFrequency_dot,show L v=0 from hv]
    simp [dot]
  · intro kill
    apply (dotProductEquiv k (Fin n)).injective
    apply LinearMap.ext
    intro x
    change dot (quotientFourierFrequency L (quotientFourierFrequency R l)) x=dot l x
    rw [quotientFourierFrequency_dot,quotientFourierFrequency_dot]
    have van := kill (x-R (L x)) (by rw [LinearMap.mem_ker,map_sub,split,sub_self])
    change _ ⬝ᵥ (_-_) = 0 at van
    rw [dotProduct_sub,sub_eq_zero] at van
    exact van.symm

variable [Fintype k]

/-- Orthogonality in every fibre, without choosing a coordinate factor
in the original box. The only multiplicity is the cardinality of the
kernel over the residue field. -/
theorem singleFT_surjectivePullback (ψ : AddChar k ℂ) (nontriv : ψ≠1)
    (L : Vec k n →ₗ[k] Vec k m) (R : Vec k m →ₗ[k] Vec k n) (split : ∀ y, L (R y)=y)
    (g : Vec k m → ℂ) (l : Vec k n) :
    let l' := quotientFourierFrequency R l
    (quotientFourierFrequency L l'=l → singleFT ψ (g ∘ L) l = (Fintype.card k:ℂ)^(finrank k L.ker) * singleFT ψ g l') ∧
    (quotientFourierFrequency L l'≠l → singleFT ψ (g ∘ L) l=0) := by
  classical
  intro l'
  let e : (Vec k m × L.ker) ≃ Vec k n := {
    toFun := fun u ↦ R u.1+u.2.val
    invFun := fun x ↦ (L x,⟨x-R (L x),by rw [LinearMap.mem_ker,map_sub,split,sub_self]⟩)
    left_inv := by
      rintro ⟨y,v⟩
      apply Prod.ext
      · change L (R y+v.val)=y
        rw [map_add,split,v.property,add_zero]
      · apply Subtype.ext
        change R y+v.val-R (L (R y+v.val))=v.val
        rw [map_add,split,v.property,add_zero,add_sub_cancel_left]
    right_inv := by intro x; change R (L x)+(x-R (L x))=x; abel }
  let a := (dotProductEquiv k (Fin n) l).comp L.ker.subtype
  have az : a=0 ↔ ∀ v∈L.ker,dot l v=0 := by
    constructor
    · intro z v hv
      exact DFunLike.congr_fun z ⟨v,hv⟩
    · intro kill
      ext v : 1
      exact kill v.val v.property
  have pair (y : Vec k m) (v : L.ker) :
      (g ∘ L) (e (y,v))*ψ (dot l (e (y,v))) = (g y*ψ (dot l' y))*ψ (a v) := by
    change g (L (R y+v.val))*ψ (l ⬝ᵥ (R y+v.val))=_
    rw [map_add,split,v.property,add_zero,dotProduct_add,AddChar.map_add_eq_mul,mul_assoc,quotientFourierFrequency_dot]
    rfl
  have eq : singleFT ψ (g ∘ L) l = singleFT ψ g l'*(if a=0 then (Fintype.card k:ℂ)^(finrank k L.ker) else 0) := by
    unfold singleFT
    rw [←e.sum_comp,Fintype.sum_prod_type]
    simp_rw [pair,←Finset.mul_sum,sum_char_linear ψ nontriv,Module.card_eq_pow_finrank (K:=k) (V:=L.ker),Nat.cast_pow]
    rw [Finset.sum_mul]
  constructor
  · intro good
    rw [eq,ite_eq_left (az.mpr ((quotientFourierFrequency_iff L R split l).mp good)),mul_comm]
  · intro bad
    rw [eq,ite_eq_right (fun zero ↦ bad ((quotientFourierFrequency_iff L R split l).mpr (az.mp zero))),mul_zero]

theorem correlationFT_surjectivePullback (ψ : AddChar k ℂ) (nontriv : ψ≠1)
    (L : Vec k n →ₗ[k] Vec k m) (R : Vec k m →ₗ[k] Vec k n) (split : ∀ y, L (R y)=y)
    (g : Vec k m → ℂ) (h l : Vec k n) :
    let l' := quotientFourierFrequency R l
    (quotientFourierFrequency L l'=l → correlationFT ψ (g ∘ L) h l = (Fintype.card k:ℂ)^(finrank k L.ker) *
        correlationFT ψ g (L h) l') ∧ (quotientFourierFrequency L l'≠l → correlationFT ψ (g ∘ L) h l=0) := by
  simpa only [correlationFT,Function.comp_def,map_add] using
    singleFT_surjectivePullback ψ nontriv L R split (fun y ↦ g (y+L h)*g y) l

/-- Fourier inversion after quotienting a residue model retains the
original set of lifts and their individual weights. The surviving
frequencies are evaluated against the original reduction map. -/
theorem originalBox_quotientFourierCompletion (ψ : AddChar k ℂ) (nontriv : ψ≠1)
    (L : Vec k n →ₗ[k] Vec k m) {α : Type*} (U : Finset α) (red : α → Vec k n) (w : α → ℂ) (g : Vec k m → ℂ) :
    ∑ x ∈ U,w x*g (L (red x)) =
      (∑ v : Vec k m,(∑ x ∈ U,w x*ψ (-dot (quotientFourierFrequency L v) (red x)))*singleFT ψ g v)/(Fintype.card k:ℂ)^m := by
  simp_rw [quotientFourierFrequency_dot]
  exact finiteFourierCompletion ψ nontriv U (fun x ↦ L (red x)) w g

private theorem maskedPhase_as_singleFT (ψ : AddChar k ℂ) (S : Set (Vec k n))
    [DecidablePred (·∈S)] (P : Vec k n → k) (l : Vec k n) :
    phaseSum ψ S (fun x ↦ P x+dot l x) = singleFT ψ (fun x ↦ if x∈S then ψ (P x) else 0) l := by
  classical
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x∈S <;> simp [hx,AddChar.map_add_eq_mul]

/-- A pair of scalar sums, with any additional restriction on the two
scalars and their endpoints. The original factor Q⁻² stays unchanged. -/
theorem scalarPiece_surjectivePullback (ψ : AddChar k ℂ) (nontriv : ψ≠1)
    (L : Vec k n →ₗ[k] Vec k m) (R : Vec k m →ₗ[k] Vec k n) (split : ∀ y, L (R y)=y)
    (G : Poly k m) (S : Set (Vec k m)) (keep : Vec k m → Vec k m → k → k → Prop) (h l : Vec k n) :
    let g := scalarPiece ψ (linearPullback L G) (L ⁻¹' S) (fun h x ↦ keep (L h) (L x)) h l
    let l' := quotientFourierFrequency R l
    (quotientFourierFrequency L l'=l → g = (Fintype.card k:ℂ)^(finrank k L.ker) * scalarPiece ψ G S keep (L h) l') ∧
      (quotientFourierFrequency L l'≠l → g=0) := by
  classical
  intro g l'
  let P (b r : k) (x : Vec k m) := b*eval x G+r*eval (x+L h) G
  let T (b r : k) := {x : Vec k m | appendMask S (L h) x ∧ keep (L h) x b r}
  let f (b r : k) (x : Vec k m) := if x∈T b r then ψ (P b r x) else 0
  have original : g = (Fintype.card k:ℂ)⁻¹^2 * ∑ b, ∑ r, singleFT ψ (f b r ∘ L) l := by
    unfold g scalarPiece
    simp only [eval_linearPullback,map_add]
    apply congrArg (fun z : ℂ ↦ (Fintype.card k:ℂ)⁻¹^2*z)
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro r _
    have sets : {x | appendMask (L ⁻¹' S) h x ∧ keep (L h) (L x) b r}=L ⁻¹' T b r := by
      ext x
      simp [T,appendMask]
    rw [sets]
    change phaseSum ψ (L ⁻¹' T b r) (fun x ↦ P b r (L x)+dot l x) = _
    rw [maskedPhase_as_singleFT ψ (L ⁻¹' T b r) (fun x ↦ P b r (L x)) l]
    apply congrArg (fun t ↦ singleFT ψ t l)
    funext x
    by_cases hx : L x∈T b r <;> simp [f,hx]
  have reduced : scalarPiece ψ G S keep (L h) l' = (Fintype.card k:ℂ)⁻¹^2 * ∑ b, ∑ r, singleFT ψ (f b r) l' := by
    unfold scalarPiece
    simp_rw [maskedPhase_as_singleFT]
    rfl
  constructor
  · intro good
    rw [original,reduced]
    simp_rw [fun b r ↦ (singleFT_surjectivePullback ψ nontriv L R split (f b r) l).1 good,←Finset.mul_sum]
    ring
  · intro bad
    rw [original]
    simp [fun b r ↦ (singleFT_surjectivePullback ψ nontriv L R split (f b r) l).2 bad]

end DimensionGrowth
