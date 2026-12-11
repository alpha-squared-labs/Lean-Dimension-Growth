/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSpatialCoverSquare
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The original spatial fraction under the scaled coordinates of the conic.
The identity is in the coordinate algebra and applies to its Artin–Schreier sheaf. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.CubicRatio
open RatioLeray
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k V : Type} [Field k] [CommRing V] [Algebra (Alg k) V] {m : ℕ}
local notation "K" => Alg k
local notation "D" => spatialRatioDenominator (K) m
local notation "O" => Localization.Away (D)
local notation "j" => algebraMap (Poly (K) (m+1)) (O)
local notation "ι" => algebraMap (K) V
local notation "last" => Fin.last m

/-- Pulling back the original cubic fraction by Z = λY and the ratio
coordinate by ρ gives λ(C(Y)+l(Y))−κρ in the entire target ring. -/
theorem spatialRatio_conicFraction (P : Poly k m) (hom : P.IsHomogeneous 3)
    (U : k) (w : Vec (K) (m+1)) (f : (O) →ₐ[(K)] V) (lam ρ : V) (Y : Fin m → V)
    (eqn : (ι) (algebraMap k (K) U) * lam^2 = ρ*(1-ρ))
    (spatial : ∀ i : Fin m, f ((j) (X i.castSucc)) = lam * Y i)
    (time : f ((j) (X (last))) = ρ) :
    f (chartFraction (D) (spatialRatioNumerator P U w)) =
      lam * (aeval Y (geometric P) + ∑ i : Fin m, (ι) (w i.castSucc) * Y i) - (ι) (w (last)) * ρ := by
  let a : Poly (K) (m+1) →ₐ[(K)] V := f.comp (IsScalarTower.toAlgHom (K) (Poly (K) (m+1)) (O))
  change a (X (last)) = ρ at time
  change ∀ i : Fin m, a (X i.castSucc) = lam * Y i at spatial
  let tail : Fin m → V := fun i ↦ a (X (i.castAdd 1))
  have coords : tail = lam • Y := funext spatial
  have input : a (rename (Fin.castAdd 1) (geometric P)) = aeval tail (geometric P) := by
    let incl := rename (R:=K) (Fin.castAdd 1 : Fin m → Fin (m+1))
    have h : a.comp incl = aeval tail := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [incl,AlgHom.comp_apply,rename_X,aeval_X,tail]
    exact DFunLike.congr_fun h _
  have scaling : aeval (lam • Y) (geometric P) = lam^3 * aeval Y (geometric P) := by
    have h := ((hom.map (algebraMap k (K))).map (ι)).eval_smul lam Y
    simpa only [geometric,MvPolynomial.eval_map,←MvPolynomial.aeval_def] using h
  have den : a (D) = ρ*(1-ρ) := by
    change a (X (last) * (1-X (last))) = _
    rw [map_mul,map_sub,map_one,time]
  have dot : a (∑ i : Fin m, C (w (i.castAdd 1)) * X (i.castAdd 1)) =
      lam * (∑ i : Fin m, (ι) (w i.castSucc) * Y i) := by
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change a (C (w i.castSucc) * X i.castSucc) = _
    rw [map_mul,show a (C (w i.castSucc)) = _ from a.commutes _,spatial]
    ring
  have nz : IsUnit (a (D)) := (IsLocalization.Away.algebraMap_isUnit («S»:=(O)) (D)).map f.toRingHom
  apply nz.mul_left_cancel
  change f ((j) (D)) * f (chartFraction (D) _) = a (D) * _
  rw [←map_mul,chartFraction_equation]
  change a (C (algebraMap k (K) U) * rename (Fin.castAdd 1) (geometric P) +
    ((∑ i : Fin m, C (w (i.castAdd 1)) * X (i.castAdd 1)) - C (w (last)) * X (last)) * (D)) = _
  rw [map_add,map_mul,map_mul,map_sub,map_mul,dot,input,coords,scaling,
    show a (C (algebraMap k (K) U)) = _ from a.commutes _,show a (C (w (last))) = _ from a.commutes _,
    time,den,←eqn]
  ring

end DimensionGrowth.CubicRatio
