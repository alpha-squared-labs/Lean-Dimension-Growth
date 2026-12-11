/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSpatialConicFrame

/-! The phase on the actual spatial cover in the one free multiplier
variable of the ternary singular frame of the count with a plane in the base. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.CubicRatio
open RatioChart RatioLeray
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem frameWithLinear {K : Type} [Field K] [Infinite K] (E : Vec K 3 ≃ₗ[K] Vec K 3)
    (P : Poly K 3) (Q H : Poly K 2) (form : linearPullback E.toLinearMap P = innerProjectionForm Q H)
    (l : Vec K 3) :
    let v := quotientFourierFrequency E.toLinearMap l
    linearPullback E.toLinearMap (P + linForm l) = innerProjectionForm (Q+C (v 0)) (H+linForm (Fin.tail v)) := by
  intro v
  rw [map_add,form]
  apply MvPolynomial.funext
  intro z
  have lin (x) : eval x (linearPullback E.toLinearMap (linForm l)) = dot v x := by
    rw [eval_linearPullback,quotientFourierFrequency_dot]
    simp only [linForm,eval_sum,eval_mul,eval_X,eval_C,dot]
  simp only [innerProjectionForm,eval_add,eval_mul,eval_X,eval_rename,eval_C,lin]
  change _ + ∑ i : Fin 3, v i * z i = _
  rw [Fin.sum_univ_succ]
  simp only [linForm,eval_sum,eval_mul,eval_X,eval_C,Fin.tail,Function.comp_apply]
  ring

private theorem splitMultiplier {K B : Type} [Field K] [CommRing B] (ι : K →+* B)
    (Q H : Poly K 2) (t c ρ : B) :
    finSuccEquiv B 2 (C t * MvPolynomial.map ι (innerProjectionForm Q H) - C c * C ρ) =
      Polynomial.C (C t * MvPolynomial.map ι Q) * Polynomial.X +
        Polynomial.C (C t * MvPolynomial.map ι H - C (c*ρ)) := by
  have tail (p : Poly B 2) : finSuccEquiv B 2 (rename Fin.succ p) = Polynomial.C p := by
    have e : (finSuccEquiv B 2).toRingHom.comp (rename Fin.succ).toRingHom = Polynomial.C := by
      ext <;> simp [finSuccEquiv_apply]
    exact DFunLike.congr_fun e p
  have constant (b : B) : finSuccEquiv B 2 (C b) = Polynomial.C (MvPolynomial.C b) :=
    (finSuccEquiv B 2).commutes b
  have inner : MvPolynomial.map ι (innerProjectionForm Q H) =
      X 0 * rename Fin.succ (MvPolynomial.map ι Q) + rename Fin.succ (MvPolynomial.map ι H) := by
    unfold innerProjectionForm
    rw [(MvPolynomial.map ι).map_add, (MvPolynomial.map ι).map_mul, map_X, map_rename, map_rename]
  rw [inner]
  let f := finSuccEquiv B 2
  have mul (x y : Poly B (2+1)) : f (x*y) = f x * f y := map_mul f x y
  have add (x y : Poly B (2+1)) : f (x+y) = f x + f y := map_add f x y
  have sub (x y : Poly B (2+1)) : f (x-y) = f x - f y := map_sub f x y
  change f _ = _
  simp only [mul,add,sub]
  dsimp only [f]
  simp only [constant,tail,finSuccEquiv_X_zero,Polynomial.C_mul,Polynomial.C_sub,MvPolynomial.C_mul]
  ring

variable {k : Type} [Field k] (U : k) (nz : U ≠ 0)
local notation "K" => Alg k
local notation "u" => algebraMap k (K) U
local notation "hu" => (map_ne_zero (algebraMap k (K))).mpr nz
local notation "A" => RatioChart.Chart (denom (u) false)
local notation "W" => KummerSign.Cover ((singularConicRadicand (u) (hu)):(A))
local notation "B" => ratioTorusSource (u) true
local notation "S" => Poly (B) 2
local notation "T" => Polynomial (S)
local notation "O" => Localization.Away (spatialRatioDenominator (K) 3)
local notation "lam" => ((lambda (u) true):(B))
local notation "r" => rho (u) true
local notation "lift" P:arg => MvPolynomial.map (algebraMap (K) (B)) P
local notation "sp" φ:arg => Spec.map (CommRingCat.ofHom φ)

/-- In the geometric singular frame the original covered phase is the
one-coordinate multiplier. Its coefficient cuts out Q = −l₀ and its
residual term retains both the other two linear frequencies and κ. -/
theorem spatialRatio_multiplierCover (P : Poly k 3) (hom : P.IsHomogeneous 3)
    (E : Vec (K) 3 ≃ₗ[(K)] Vec (K) 3) (Q H : Poly (K) 2)
    (form : linearPullback E.toLinearMap (geometric P) = innerProjectionForm Q H) :
    ∃ (cover : (W) →+* (T)) (base : (A) →+* (O)) (f : (O) →ₐ[(K)] (T)),
      IsPullback (sp cover) (sp f.toRingHom) (Spec.algebraMap (A) (W)) (sp base) ∧
      ∀ w : Vec (K) 4,
        let v := quotientFourierFrequency E.toLinearMap (fun i : Fin 3 ↦ w i.castSucc)
        f (chartFraction (spatialRatioDenominator (K) 3) (spatialRatioNumerator P U w)) =
          Polynomial.C (C (lam) * lift (Q+C (v 0))) * Polynomial.X +
            Polynomial.C (C (lam) * lift (H+linForm (Fin.tail v)) - C (algebraMap (K) (B) (w (Fin.last 3)) * (r))) := by
  obtain ⟨cover,base,f,pb,values⟩ := spatialRatio_framedConicCover U nz E
  let t := (finSuccEquiv (B) 2).restrictScalars (K)
  refine ⟨t.toRingHom.comp cover,base,t.toAlgHom.comp f,pb _ t.toRingEquiv,?_⟩
  intro w v
  let l := fun i : Fin 3 ↦ w i.castSucc
  let Y := fun i : Fin 3 ↦ lift (linForm (E.toLinearMap.toMatrix' i))
  let coeff : (K) →ₐ[(K)] (B) := Algebra.ofId _ _
  have read : aeval Y = (mapAlgHom coeff).comp (linearPullback E.toLinearMap) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [aeval_X,AlgHom.comp_apply,linearPullback,mapAlgHom_apply]
    rfl
  have sum : aeval Y (geometric P) + ∑ i : Fin 3, algebraMap (K) (Poly (B) 3) (l i) * Y i =
      lift (innerProjectionForm (Q+C (v 0)) (H+linForm (Fin.tail v))) := by
    rw [←frameWithLinear E (geometric P) Q H form l]
    change _ = ((mapAlgHom coeff).comp (linearPullback E.toLinearMap)) (geometric P+linForm l)
    rw [←read]
    simp only [map_add,linForm,map_sum,map_mul,aeval_C,aeval_X]
  change finSuccEquiv (B) 2 (f _) = _
  rw [values P hom w]
  change finSuccEquiv (B) 2 (C (lam) * (aeval Y (geometric P) +
    ∑ i : Fin 3, algebraMap (K) (Poly (B) 3) (l i) * Y i) -
    C (algebraMap (K) (B) (w (Fin.last 3))) * C (r)) = _
  rw [sum]
  exact splitMultiplier _ _ _ _ _ _

end DimensionGrowth.CubicRatio
