/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularReductionCertificate
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.HeavyOutputs.ThreeHeavyPlaneModels

/-! Scaling and specialization of the geometric pencil in the original coordinates. -/
public noncomputable section
open Module NumberField MvPolynomial
namespace DimensionGrowth.RegularPencil

theorem pencilCase_scale {K : Type} [Field K] {n m : ℕ} {F : Poly K n} {a : K}
    (hom : F.IsHomogeneous 3) (nz : a≠0) {cond : Pencil (Alg K) m → Prop}
    (branch : pencilCase F m cond) : pencilCase (a • F) m cond := by
  let ι := algebraMap K (Alg K)
  obtain ⟨P,eff,⟨L,onto,values⟩,low,keep⟩ := branch
  obtain ⟨s,root⟩ := IsAlgClosed.exists_pow_nat_eq (ι a) (by decide : 0<3)
  have ns : s≠0 := fun z ↦ (map_ne_zero ι).mpr nz (by simpa [z] using root.symm)
  have rank : effective (a • F)=effective F :=
    congrArg (fun V : Submodule K (Poly K n) ↦ finrank K V) (scaled_partialSpan F id a nz)
  refine ⟨P,rank.trans eff,⟨s • L,LinearMap.range_eq_top.mp ((LinearMap.range_smul L s ns).trans
    (LinearMap.range_eq_top.mpr onto)),?_⟩,low,keep⟩
  intro x
  have scale : eval x (geometric (a • F))=eval (s • x) (geometric F) := by
    change eval x (map ι (a • F))=eval (s • x) (map ι F)
    rw [(hom.map ι).eval_smul,root]
    simp [smul_eq_C_mul]
  simpa only [map_smul,LinearMap.smul_apply] using scale.trans (values (s • x))

theorem pencilCase_certificate (m n : ℕ) (K : Type) [Field K] [NumberField K] :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2≤T → F.IsHomogeneous 3 →
      (∀ a, integralWidth (F.coeff a : K) T) →
      let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → pencilCase f m Pencil.regular →
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm : ℝ)≤T^D ∧
        ∀ (k : Type) [Field k] (ρ : 𝓞 K →+* k), ρ z≠0 →
          geoForm 3 (map ρ F) ∧ pencilCase (map ρ F) m Pencil.regular := by
  obtain ⟨D,cert⟩ := SixRegular.geometricCertificateAt m K n
  refine ⟨D,?_⟩
  rintro F T two hom width f geo ⟨P,eff,model,low,reg⟩
  obtain ⟨z,nz,sz,keep⟩ := cert F T two hom width eff ⟨P,model,low,reg⟩
  refine ⟨z,nz,sz,?_⟩
  intro k _ ρ good
  obtain ⟨integral,rank,Q,modelQ,lo,rQ⟩ := keep k ρ good
  exact ⟨integral geo,Q,rank,modelQ,lo,rQ⟩

end DimensionGrowth.RegularPencil
