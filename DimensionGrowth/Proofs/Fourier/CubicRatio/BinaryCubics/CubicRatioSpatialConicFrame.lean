/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSpatialConicFraction
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSingularConicCoordinates

/-! The spatial morphism of the conic cover and its cubic fraction, in
one and the same geometrically chosen frame of the count with a plane in the base. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.CubicRatio
open RatioChart RatioLeray
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {m : ℕ} (U : k) (nz : U ≠ 0)
local notation "K" => Alg k
local notation "u" => algebraMap k (K) U
local notation "hu" => (map_ne_zero (algebraMap k (K))).mpr nz
local notation "A" => RatioChart.Chart (denom (u) false)
local notation "W" => KummerSign.Cover ((singularConicRadicand (u) (hu)):(A))
local notation "B" => ratioTorusSource (u) true
local notation "V" => Poly (B) m
local notation "D" => spatialRatioDenominator (K) m
local notation "O" => Localization.Away (D)
local notation "j" => algebraMap (Poly (K) (m+1)) (O)
local notation "lam" => (MvPolynomial.C ((lambda (u) true):(B)) : V)
local notation "r" => (MvPolynomial.C (rho (u) true) : V)
local notation "sp" φ:arg => Spec.map (CommRingCat.ofHom φ)

/-- The square over the original punctured ratio line is Cartesian with
the spatial coordinates already scaled by λ and expressed in the chosen
linear frame. The equality for the original Artin–Schreier function holds
in that very cover algebra, for every geometric frequency. -/
theorem spatialRatio_framedConicCover (E : Vec (K) m ≃ₗ[(K)] Vec (K) m) :
    ∃ (cover : (W) →+* (V)) (base : (A) →+* (O)) (f : (O) →ₐ[(K)] (V)),
      (∀ (T : Type) [CommRing T] (g : (V) ≃+* T),
        IsPullback (sp (g.toRingHom.comp cover)) (sp (g.toRingHom.comp f.toRingHom))
          (Spec.algebraMap (A) (W)) (sp base)) ∧
      ∀ (P : Poly k m), P.IsHomogeneous 3 → ∀ w : Vec (K) (m+1),
        let Y := fun i : Fin m ↦ MvPolynomial.map (algebraMap (K) (B)) (linForm (E.toLinearMap.toMatrix' i))
        f (chartFraction (D) (spatialRatioNumerator P U w)) =
          (lam) * (aeval Y (geometric P) + ∑ i : Fin m, algebraMap (K) (V) (w i.castSucc) * Y i) -
          algebraMap (K) (V) (w (Fin.last m)) * (r) := by
  obtain ⟨e,read,square⟩ := spatialRatio_coverSquare (u) (hu) m
  obtain ⟨h,hρ,_⟩ := singularConicCover_coordinates (u) (hu)
  obtain ⟨frame,coords⟩ := singularConic_spatialFrameCoordinates E (lambda (u) true)
  let g : Poly (W) m ≃ₐ[(K)] (V) := (mapAlgEquiv (Fin m) h.symm).trans (frame.restrictScalars (K))
  let μ : Poly (A) m →ₐ[(K)] Poly (W) m := mapAlgHom (IsScalarTower.toAlgHom (K) (A) (W))
  let f := g.toAlgHom.comp (μ.comp e.toAlgHom)
  refine ⟨g.toRingHom.comp MvPolynomial.C,e.symm.toRingHom.comp MvPolynomial.C,f,fun T _ cert ↦ square T (g.toRingEquiv.trans cert),?_⟩
  intro P hom w Y
  apply spatialRatio_conicFraction P hom U w f (lam) (r) Y
  · change MvPolynomial.C (algebraMap (K) (B) (u)) * _ = _
    have hrel : algebraMap (K) (B) (u) * (lambda (u) true : B)^2 = rho (u) true * (1-rho (u) true) :=
      (relation (u) true).symm
    simpa only [map_mul,map_sub,map_one,map_pow] using congrArg (MvPolynomial.C (σ:=Fin m)) hrel
  · intro i
    have x : e ((j) (X i.castSucc)) = X i := by
      simpa only [aeval_X,Fin.lastCases_castSucc] using read (X i.castSucc)
    change frame (MvPolynomial.map h.symm (μ (e ((j) (X i.castSucc))))) = _
    rw [x]
    simpa only [μ,mapAlgHom_apply,map_X] using coords i
  · have t : e ((j) (X (Fin.last m))) = MvPolynomial.C (chartT (u) false) := by
      simpa only [aeval_X,Fin.lastCases_last] using read (X (Fin.last m))
    change frame (MvPolynomial.map h.symm (μ (e ((j) (X (Fin.last m)))))) = _
    rw [t]
    have val : h.symm (algebraMap (A) (W) (chartT (u) false)) = rho (u) true := by
      rw [←hρ,h.symm_apply_apply]
    simp only [μ,mapAlgHom_apply,map_C]
    change frame (MvPolynomial.C (h.symm (algebraMap (A) (W) (chartT (u) false)))) = (r)
    rw [val]
    exact frame.commutes _

end DimensionGrowth.CubicRatio
