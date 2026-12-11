/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.Curves.TopTwistCurveSeparatingCoordinate
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPolynomialImageGrid
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-! Comparing rational counts and character sums after separating the
geometric fibres. A rational point of an injective image has a rational
preimage because its unique geometric preimage is fixed by Frobenius. -/

@[expose] public noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k] {n : ℕ}

/-- Original-field points in a finite geometric set. -/
def curveRationalFibre (F : Finset (Vec (Alg k) n)) : Finset (Vec k n) :=
  univ.filter (fun x ↦ extendVec (algebraMap k (Alg k)) x∈F)

theorem curveRationalFibre_card (F : Finset (Vec (Alg k) n)) : (curveRationalFibre F).card≤F.card := by
  apply card_le_card_of_injOn (f:=extendVec (algebraMap k (Alg k)))
  · exact fun _ hx ↦ (mem_filter.mp hx).2
  exact fun _ _ _ _ eq ↦ funext fun i ↦ (algebraMap k (Alg k)).injective (congrFun eq i)

/-- Project to the auxiliary linear coordinate and the original phase level. -/
def curvePlaneProjection {K : Type} [Field K] (t : K) (x : Vec K (n+1)) : Vec K 2 :=
  ![curveProjectionValue t x,x (Fin.last n)]

theorem curvePlaneProjection_map {K L : Type} [Field K] [Field L] (f : K →+* L) (t : K) (x : Vec K (n+1)) :
    extendVec f (curvePlaneProjection t x)=curvePlaneProjection (f t) (extendVec f x) := by
  ext i
  fin_cases i <;> simp [curvePlaneProjection,curveProjectionValue,extendVec]

theorem curveProjection_rationalCard (t : k) (F : Finset (Vec (Alg k) (n+1)))
    (stable : ∀ (σ : Alg k ≃ₐ[k] Alg k) x,x∈F → extendVec σ.toRingHom x∈F)
    (inj : Set.InjOn (curveProjectionValue (algebraMap k (Alg k) t)) (F : Set (Vec (Alg k) (n+1)))) :
    (curveRationalFibre F).card=(curveRationalFibre (F.image (curvePlaneProjection (algebraMap k (Alg k) t)))).card := by
  classical
  let ι := algebraMap k (Alg k)
  let J := curvePlaneProjection (n:=n) (ι t)
  have faithful : Set.InjOn J (F : Set (Vec (Alg k) (n+1))) := fun _ hx _ hy eq ↦ inj hx hy (congrFun eq 0)
  have comp (x : Vec k (n+1)) : extendVec ι (curvePlaneProjection t x)=J (extendVec ι x) :=
    curvePlaneProjection_map ι t x
  have injectVec {m : ℕ} : Function.Injective (extendVec ι : Vec k m → Vec (Alg k) m) :=
    fun _ _ eq ↦ funext fun i ↦ ι.injective (congrFun eq i)
  apply card_bij (fun x _ ↦ curvePlaneProjection t x)
  · intro x hx
    apply mem_filter.mpr
    exact ⟨mem_univ _,comp x ▸ mem_image_of_mem _ (mem_filter.mp hx).2⟩
  · intro x hx y hy eq
    exact injectVec (faithful (mem_filter.mp hx).2 (mem_filter.mp hy).2
      ((comp x).symm.trans ((congrArg (extendVec ι) eq).trans (comp y))))
  · intro y hy
    obtain ⟨x,hx,hit⟩ := mem_image.mp (mem_filter.mp hy).2
    change J x=extendVec ι y at hit
    let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k (Alg k)
    have frob : extendVec σ.toRingHom x=x := by
      apply faithful (stable σ x hx) hx
      change curvePlaneProjection (ι t) _=J x
      rw [←show σ.toRingHom (ι t)=ι t from σ.commutes t,←curvePlaneProjection_map]
      change extendVec σ.toRingHom (J x)=J x
      rw [hit]
      exact funext fun i ↦ σ.commutes (y i)
    have rat (i) : ∃ b : k,ι b=x i := by
      apply (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (K:=k) (x i)).mp
      exact congrFun frob i
    choose b hb using rat
    have ex : extendVec ι b=x := funext hb
    exact ⟨b,mem_filter.mpr ⟨mem_univ _,ex ▸ hx⟩,injectVec ((comp b).trans (ex ▸ hit))⟩

/-- The original coordinate sum is the Fourier coefficient of the
rational fibre cardinalities. -/
theorem curveMaskedSum_by_level (S : Set (Vec (Alg k) (n+1)))
    (F : k → Finset (Vec (Alg k) (n+1)))
    (mem : ∀ y x,x∈F y ↔ x∈S ∧ x (Fin.last n)=algebraMap k (Alg k) y) (ψ : AddChar k ℂ) :
    topTwistMaskedSum S (X (Fin.last n)) ψ=∑ y : k,((curveRationalFibre (F y)).card : ℂ)*ψ y := by
  let ι := algebraMap k (Alg k)
  have inner (y : k) : ((curveRationalFibre (F y)).card : ℂ)*ψ y=
      ∑ x : Vec k (n+1),if extendVec ι x∈S ∧ x (Fin.last n)=y then ψ y else 0 := by
    rw [←nsmul_eq_mul,←sum_const]
    simp only [curveRationalFibre,sum_filter,mem]
    apply sum_congr rfl
    intro x _
    simp only [extendVec,ι,(algebraMap k (Alg k)).injective.eq_iff]
  simp only [inner]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  change (if extendVec ι x∈S then ψ (eval x (X (Fin.last n))) else 0)=_
  by_cases hx : extendVec ι x∈S <;> simp [hx]

end DimensionGrowth
