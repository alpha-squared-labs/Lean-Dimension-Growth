/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanInduction
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldSectionRank
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import Mathlib.Algebra.MvPolynomial.Funext

/-! A geometric pencil model persists in both directions along the
effective quotient over the ground field. No individual member of the
pencil or of its radical needs to descend to that field. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- A presentation with as many variables as the effective cubic
descends through any of its full-rank linear quotients. -/
theorem presents_effectiveQuotient_iff {k : Type} [Field k] [Infinite k] {n s : ℕ}
    {E : Type} [AddCommGroup E] [Module k E] [FiniteDimensional k E] (size : finrank k E=s)
    (L : Vec k n →ₗ[k] Vec k s) (onto : Function.Surjective L) {F : Poly k n} {G : Poly k s}
    (values : ∀ x, eval x F=eval (L x) G) (full : effective G=s) (f : E → k) :
    presents F f ↔ presents G f := by
  constructor
  · rintro ⟨T,sur,model⟩
    obtain ⟨J,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
    obtain ⟨R,inverse⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
    have lj (x) : L (J x)=x := DFunLike.congr_fun right x
    have tr (x) : T (R x)=x := DFunLike.congr_fun inverse x
    let X := T.comp J
    have evalG (x) : eval x G=f (X x) := (lj x ▸ (values (J x)).symm).trans (model (J x))
    have pull : G=linearPullback (R.comp X) F := MvPolynomial.funext fun x ↦ calc
      eval x G = f (X x) := evalG x
      _ = eval (R (X x)) F := (tr (X x) ▸ model (R (X x))).symm
      _ = _ := (eval_linearPullback (R.comp X) x F).symm
    have inj := fullRank_cubicFrame_injective (R.comp X) F (pull ▸ full)
    have injX : Function.Injective X := fun _ _ eq ↦ inj (congrArg R eq)
    exact ⟨X,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [finrank_fin_fun,size])).mp injX,evalG⟩
  · rintro ⟨T,sur,model⟩
    exact ⟨T.comp L,sur.comp onto,fun x ↦ (values x).trans (model (L x))⟩

theorem pencilCase_effectivePresentation {K : Type} [Field K] [CharZero K] {n : ℕ}
    (m : ℕ) (cond : Pencil (Alg K) m → Prop) (F : Poly K n) :
    pencilCase F m cond ↔ ∃ G : Poly K (m+2), pencilCase G m cond ∧ presents F (fun x ↦ eval x G) := by
  let k := Alg K
  let transfer (G : Poly K (m+2)) (L : Vec K n →ₗ[K] Vec K (m+2))
      (onto : Function.Surjective L) (values : ∀ x,eval x F=eval (L x) G) (rank : effective G=m+2)
      (P : Pencil k m) : P.hasModel (geometric F) ↔ P.hasModel (geometric G) := by
    let Q := (L.toMatrix'.map (algebraMap K k)).mulVecLin
    have ground : F=linearPullback L G := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback ..).symm
    have geom : geometric F=linearPullback Q (geometric G) := ground ▸ linearPullback_baseChange _ L G
    have size : finrank k (Vec k m × Vec k 2)=m+2 := by rw [finrank_prod,finrank_fin_fun,finrank_fin_fun]
    exact presents_effectiveQuotient_iff size Q (geometricQuotient_surjective L onto)
      (fun x ↦ geom ▸ eval_linearPullback Q x (geometric G)) ((effective_baseChange G).trans rank) _
  constructor
  · rintro ⟨P,eff,model,low,ok⟩
    obtain ⟨G,L,onto,values⟩ := effective_presentation F eff
    have rank := (surjectiveQuotient_effective L onto values).symm.trans eff
    exact ⟨G,⟨P,rank,(transfer G L onto values rank P).mp model,low,ok⟩,L,onto,values⟩
  · rintro ⟨G,⟨P,rank,model,low,ok⟩,L,onto,values⟩
    exact ⟨P,(surjectiveQuotient_effective L onto values).trans rank,
      (transfer G L onto values rank P).mpr model,low,ok⟩

end DimensionGrowth
