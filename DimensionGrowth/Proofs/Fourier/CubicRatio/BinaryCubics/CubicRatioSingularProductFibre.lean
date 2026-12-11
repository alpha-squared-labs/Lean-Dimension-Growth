/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSingularConicBaseChange
import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleAffineGermFibreSquare

/-! On the residual product in the singular cubic argument the whole
fibre over any field point of the fixed quadratic curve is precisely the
ratio conic over that field, with its two original phase coordinates. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Algebra.TensorProduct
open scoped TensorProduct
namespace DimensionGrowth.CubicRatio
open RatioChart EtaleNearbyCycles
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K B E : Type} [Field K] [CommRing B] [Field E] [Algebra K B] [Algebra B E] [Algebra K E]
  [IsScalarTower K B E] (U : K)
local notation "S" => ratioTorusSource U true
local notation "P" => (S) ⊗[K] B
local notation "u'" => algebraMap K E U
local notation "Z" => ratioTorusSource (u') true
local notation "t" => includeRight (R:=K) (A:=(S)) (B:=B)
local notation "sp" a:arg => Spec.map (CommRingCat.ofHom a)

/-- The identifications keep the exact residual phase λb−κρ after
specialization even at a nonclosed point of a possibly nonreduced base. -/
theorem singularConic_productFibre : ∃ h : (P) →+* (Z),
    IsPullback (sp h) (Spec.algebraMap E (Z)) (sp (t).toRingHom) (Spec.algebraMap B E) ∧
    (∀ a : K, h (algebraMap K (P) a) = algebraMap E (Z) (algebraMap K E a)) ∧
    ∀ (b : B) (κ : K), h (((lambda U true : S) ⊗ₜ[K] b) -
      ((algebraMap K (S) κ * rho U true) ⊗ₜ[K] (1:B))) =
      (lambda (u') true : Z) * algebraMap E (Z) (algebraMap B E b) -
        algebraMap E (Z) (algebraMap K E κ) * rho (u') true := by
  obtain ⟨e,el,er⟩ := singularConic_scalarExtension (E:=E) U
  let a := affineBaseChangeMap K (S) B E
  let eqv := ((Algebra.TensorProduct.comm K (S) E).toRingEquiv.trans e.toRingEquiv)
  let h := eqv.toRingHom.comp a.toRingHom
  let i := Scheme.Spec.mapIso eqv.toCommRingCatIso.op
  have lef : i.hom ≫ (sp a.toRingHom) = sp h := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [←Spec.map_comp]
    rfl
  have rig : i.hom ≫ (sp (includeRight (R:=K) (A:=(S)) (B:=E)).toRingHom) = Spec.algebraMap E (Z) := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [←Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change e (x ⊗ₜ[K] (1:S)) = algebraMap E (Z) x
    exact e.commutes x
  have simple (s : S) (x : B) : h (s ⊗ₜ[K] x) =
      algebraMap E (Z) (algebraMap B E x) * e (1 ⊗ₜ[K] s) := by
    change e ((algebraMap B E x) ⊗ₜ[K] s) = _
    rw [←e.commutes,←map_mul]
    apply congrArg e
    change _ = ((algebraMap B E x) ⊗ₜ[K] (1:S)) * (1 ⊗ₜ[K] s)
    rw [tmul_mul_tmul,mul_one,one_mul]
  have scalar (κ : K) : e (1 ⊗ₜ[K] algebraMap K (S) κ) = algebraMap E (Z) (algebraMap K E κ) := by
    let j := includeRight (R:=K) (A:=E) (B:=(S))
    change e (j (algebraMap K (S) κ)) = _
    rw [j.commutes,IsScalarTower.algebraMap_apply K E (E ⊗[K] (S)),e.commutes]
  refine ⟨h,?_,?_,?_⟩
  · rw [←lef,←rig]
    exact (affineBaseChangeMap_isPullback K (S) B E).of_iso' i (.refl _) (.refl _) (.refl _)
      (by simp [a,i]) (by simp [i]) (by simp) (by simp)
  · intro c
    change h (algebraMap K (S) c ⊗ₜ[K] (1:B)) = _
    rw [simple,scalar,map_one,map_one,one_mul]
  · intro b κ
    change e (1 ⊗ₜ[K] (lambda U true:S)) = _ at el
    change e (1 ⊗ₜ[K] rho U true) = _ at er
    have prod : e (1 ⊗ₜ[K] (algebraMap K (S) κ * rho U true)) =
        e (1 ⊗ₜ[K] algebraMap K (S) κ) * e (1 ⊗ₜ[K] rho U true) := by rw [←map_mul,tmul_mul_tmul,one_mul]
    rw [map_sub,simple,simple,prod,er,el,scalar,map_one,map_one,one_mul,mul_comm]

end DimensionGrowth.CubicRatio
