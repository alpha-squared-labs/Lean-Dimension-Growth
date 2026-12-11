/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSpatialLineCoordinates
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioSmoothLeadingParameter

/-! On the punctured ratio line the original spatial fraction has a
unit multiple of the cubic as leading form, for every geometric frequency. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.CubicRatio
open RatioLeray RatioChart
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
variable {k : Type} [Field k] (m : ℕ) (P : Poly k m) (hom : P.IsHomogeneous 3) (U : k) (nz : U ≠ 0)
local notation "K" => Alg k
local notation "u" => algebraMap k (K) U
local notation "S" => RatioChart.Chart (denom (u) false)
local notation "A" => Poly (S) m
local notation "D" => spatialRatioDenominator (K) m
local notation "O" => Localization.Away (D)
local notation "ι" => algebraMap (K) (S)
local notation "j" => algebraMap (Poly (K) (m+1)) (O)
local notation "t" => chartT (u) false
local notation "z" => Fin.lastCases (motive := fun _ : Fin (m+1) ↦ (A)) (C (t)) (fun i : Fin m ↦ X i : Fin m → (A))

include hom nz in
theorem spatialRatio_smoothLineCoordinates : ∃ (e : (O) ≃ₐ[(K)] (A)) (v : (S)ˣ), ∀ w : Vec (K) (m+1),
    let F := e (chartFraction (D) (spatialRatioNumerator P U w))
    F.totalDegree ≤ 3 ∧ homogeneousComponent 3 F = C (v:(S)) * map (ι) (geometric P) := by
  obtain ⟨e,read⟩ := spatialRatio_lineCoordinates (u) m
  let h := lineEquiv (u) ((map_ne_zero _).mpr nz)
  let v := Units.map h.toRingHom.toMonoidHom (lambda (u) false)
  have scalar : ((t)*(1-(t))) * (v:S) = (ι) (u) := by
    have b := congrArg h (binaryLineScalar_relation (u))
    have hr : h (rho (u) false) = (t) := lineEquiv_rho _ _
    change (t)*(1-(t))*h (lambda (u) false : ratioTorusSource (u) false) = (ι) (u)
    simpa only [map_mul,map_sub,map_one,hr,h.commutes] using b
  refine ⟨e,v,?_⟩
  intro w F
  let a : Poly (K) (m+1) →ₐ[(K)] (A) := aeval (z)
  let D₀ : S := (t)*(1-(t))
  have den : a (D) = C D₀ := by
    simp only [a,spatialRatioDenominator,map_mul,map_sub,map_one,aeval_X,Fin.lastCases_last,D₀]
  have units : IsUnit (a (D)) := (read (D)) ▸ (IsLocalization.Away.algebraMap_isUnit («S»:=(O)) (D)).map e.toRingHom
  let l := ∑ i : Fin m, C ((ι) (w i.castSucc)) * (X i : A)
  let b : S := (ι) (w (Fin.last m))*(t)
  let G := map (ι) (geometric P)
  have subst : a (rename (Fin.castAdd 1) (geometric P)) = G := by
    let e₀ := rename (R:=K) (Fin.castAdd 1 : Fin m → Fin (m+1))
    have same : a.comp e₀ = mapAlgHom (σ:=Fin m) (Algebra.ofId (K) (S)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [a,e₀,AlgHom.comp_apply,rename_X,aeval_X,mapAlgHom_apply,map_X]
      exact Fin.lastCases_castSucc ..
    exact DFunLike.congr_fun same _
  have dot : a (∑ i : Fin m, C (w (i.castAdd 1))*X (i.castAdd 1)) = l := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (aeval (z)) (C (w i.castSucc) * X i.castSucc) = _
    rw [map_mul,aeval_C,aeval_X,Fin.lastCases_castSucc]
    rfl
  have phase : F = C (v:S) * G + (l-C b) := by
    apply units.mul_left_cancel
    calc
      a (D) * F = e ((j) (D) * chartFraction (D) (spatialRatioNumerator P U w)) := by rw [map_mul,read]
      _ = a (spatialRatioNumerator P U w) := by rw [chartFraction_equation,read]
      _ = a (D) * (C (v:S)*G + (l-C b)) := by
        change a (C (u) * rename (Fin.castAdd 1) (geometric P) +
          ((∑ i : Fin m, C (w (i.castAdd 1))*X (i.castAdd 1)) - C (w (Fin.last m))*X (Fin.last m))*(D)) = _
        rw [map_add,map_mul,map_mul,map_sub,map_mul,subst,dot,den]
        have ca (x : K) : a (C x) = C ((ι) x) := a.commutes x
        rw [ca,ca]
        change C ((ι) (u))*G + (l - C ((ι) (w (Fin.last m))) * a (X (Fin.last m))) * C D₀ = _
        rw [show a (X (Fin.last m)) = C (t) from (aeval_X ..).trans (Fin.lastCases_last ..)]
        have sc : C D₀ * (C (v:S) : A) = C ((ι) (u)) := by rw [←map_mul,scalar]
        rw [mul_add,←mul_assoc,sc,←map_mul,mul_comm (C D₀) (l-C b)]
  have cubic := (hom.map (algebraMap k (K))).map (ι)
  have top : (C (v:S)*G).IsHomogeneous 3 := cubic.C_mul _
  have linear : l.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X _ _
  have low : (l-C b).totalDegree ≤ 1 := (totalDegree_sub _ _).trans
    (max_le linear.totalDegree_le (by simp))
  rw [phase]
  refine ⟨(totalDegree_add _ _).trans (max_le top.totalDegree_le (low.trans (by decide))),?_⟩
  rw [map_add,homogeneousComponent_eq_self top,homogeneousComponent_eq_zero _ _ (low.trans_lt (by decide : 1 < 3)),add_zero]

end DimensionGrowth.CubicRatio
