/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularReductionCertificate
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.ResidueCubicQuotient
import Mathlib.Algebra.MvPolynomial.Funext

/-! Adapt the residue cubic to the actual six tangent coordinates and its
two normal coordinates, while retaining an exact polynomial identity
from the original reduction. -/

public noncomputable section
open Module MvPolynomial NumberField
namespace DimensionGrowth.SixRegular
variable {k : Type} [Field k] [Fintype k] {n : ℕ}

/-- An actual pencil presentation is represented by a split quotient and
a cubic in the coordinate order used for completing the six squares. -/
theorem splitModelAt (m : ℕ) {F : Poly k n} (size : 3≤Fintype.card k) (geo : geoForm 3 F) (rank : effective F=(m+2))
    (P : Pencil k m) (model : P.hasModel F) :
    ∃ (H : Poly k (m+2)) (L : Vec k n →ₗ[k] Vec k (m+2)) (J : Vec k (m+2) →ₗ[k] Vec k n),
      (∀ y,L (J y)=y) ∧ F=linearPullback L H ∧ geoForm 3 H ∧ effective H=(m+2) ∧
        ∀ x t,eval (Fin.append x t) H=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C := by
  obtain ⟨D,onto,value⟩ := model
  let e := splitEndpointCoordinates k m 2
  let L := e.symm.toLinearMap.comp D
  have sur : Function.Surjective L := e.symm.surjective.comp onto
  obtain ⟨J,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  have split (y) : L (J y)=y := DFunLike.congr_fun right y
  have pairs (y) : D (J y)=e y := (e.apply_symm_apply _).symm.trans (congrArg e (split y))
  let H := linearPullback J F
  have hom : H.IsHomogeneous 3 := homogeneous_linearPullback J geo.1
  have poly : F=linearPullback L H := by
    apply geo.1.funext_of_le_card (homogeneous_linearPullback L hom)
    · intro x
      have hit : D (J (L x))=D x := (pairs _).trans (e.apply_symm_apply _)
      rw [eval_linearPullback,show eval (L x) H=eval (J (L x)) F from eval_linearPullback ..,value,value (J (L x)),hit]
    · rw [Cardinal.mk_fintype]; exact_mod_cast size
  refine ⟨H,L,J,split,poly,splitQuotient_geoForm L J split geo hom poly,?_,?_⟩
  · exact (effective_le_variables H).antisymm (rank.symm.le.trans ((congrArg effective poly).le.trans (effective_pullback_le_effective L H)))
  intro x t
  have point : D (J (Fin.append x t))=(x,t) := (pairs _).trans (e.apply_symm_apply (x,t))
  rw [show eval (Fin.append x t) H=eval (J (Fin.append x t)) F from eval_linearPullback ..,value,point]

/-- The same certificate produces a geometrically integral polynomial
in the six-plus-two coordinates at every admissible prime. -/
theorem framedCertificateAt (m : ℕ) (hm : 5≤m) (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2≤T →
      (∀ d, integralWidth (F.coeff d : K) T) →
      let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → pencilCase f m Pencil.regular →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm : ℝ)≤T^D ∧
        ∀ (k : Type) [Field k] [Fintype k] (ρ : 𝓞 K →+* k),ρ z≠0 → m<ringChar k →
          let G := map ρ F
          ∃ (H : Poly k (m+2)) (L : Vec k n →ₗ[k] Vec k (m+2)) (J : Vec k (m+2) →ₗ[k] Vec k n) (P : Pencil k m),
            (∀ y,L (J y)=y) ∧ G=linearPullback L H ∧ geoForm 3 H ∧ effective H=(m+2) ∧
            P.regular ∧ P.minRank 3 ∧ (∀ t,t≠0 → 3≤(MovingEightPair.geometricMember P t).rank) ∧
            ∀ x t,eval (Fin.append x t) H=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C := by
  obtain ⟨D,certificate⟩ := reductionCertificateAt m hm K n
  refine ⟨D,?_⟩
  intro F T big width f geo branch
  obtain ⟨z,nz,norm,keep⟩ := certificate F T big width geo branch
  refine ⟨z,nz,norm,?_⟩
  intro k _ _ ρ good char G
  obtain ⟨geom,rank,P,model,reg,low,geometricLow⟩ := keep k ρ good char
  have size : 3≤Fintype.card k := (show 3≤ringChar k by omega).trans (Nat.le_of_dvd Fintype.card_pos
    ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  obtain ⟨H,L,J,right,poly,geoH,full,value⟩ := splitModelAt m size geom rank P model
  exact ⟨H,L,J,P,right,poly,geoH,full,reg,low,geometricLow,value⟩

/-- The geometric rank hypotheses for opposite scalars and the actual model
for the endpoint mask and square completion hold at the same prime. -/
theorem framedCertificateWithGeometryAt (m : ℕ) (hm : 5≤m) (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2≤T →
      (∀ d, integralWidth (F.coeff d : K) T) →
      let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → pencilCase f m Pencil.regular →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm : ℝ)≤T^D ∧
        ∀ (k : Type) [Field k] [Fintype k] (ρ : 𝓞 K →+* k),ρ z≠0 → m<ringChar k →
          let G := map ρ F
          geoForm 3 G ∧ effective G=(m+2) ∧ geoModelAt m (geometric G) ∧
          ∃ (H : Poly k (m+2)) (L : Vec k n →ₗ[k] Vec k (m+2)) (J : Vec k (m+2) →ₗ[k] Vec k n) (P : Pencil k m),
            (∀ y,L (J y)=y) ∧ G=linearPullback L H ∧ geoForm 3 H ∧ effective H=(m+2) ∧
            P.regular ∧ P.minRank 3 ∧ (∀ t,t≠0 → 3≤(MovingEightPair.geometricMember P t).rank) ∧
            ∀ x t,eval (Fin.append x t) H=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C := by
  obtain ⟨D,certificate⟩ := geometricCertificateAt m K n
  refine ⟨D,?_⟩
  intro F T big width f geo branch
  obtain ⟨P,full,model,low,reg⟩ := branch
  obtain ⟨z,nz,norm,keep⟩ := certificate F T big (IsHomogeneous.of_map RingOfIntegers.coe_injective geo.1) width full ⟨P,model,low,reg⟩
  refine ⟨z,nz,norm,?_⟩
  intro k _ _ ρ good char G
  obtain ⟨reduced,rank,geom⟩ := keep k ρ good
  obtain ⟨U,has,minU,regU⟩ := geom
  obtain ⟨Q,actual,regQ,lowQ,geometricLow⟩ := RegularPencil.residueModel hm char (reduced geo) ⟨U,rank,has,minU,regU⟩
  have size : 3≤Fintype.card k := (show 3≤ringChar k by omega).trans (Nat.le_of_dvd Fintype.card_pos
    ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  obtain ⟨H,L,J,right,poly,geoH,eff,value⟩ := splitModelAt m size (reduced geo) rank Q actual
  exact ⟨reduced geo,rank,⟨U,has,minU,regU⟩,H,L,J,Q,right,poly,geoH,eff,regQ,lowQ,geometricLow,value⟩

theorem splitModel {F : Poly k n} (size : 3≤Fintype.card k) (geo : geoForm 3 F) (rank : effective F=8)
    (P : Pencil k 6) (model : P.hasModel F) :
    ∃ (H : Poly k 8) (L : Vec k n →ₗ[k] Vec k 8) (J : Vec k 8 →ₗ[k] Vec k n),
      (∀ y,L (J y)=y) ∧ F=linearPullback L H ∧ geoForm 3 H ∧ effective H=8 ∧
        ∀ x t,eval (Fin.append x t) H=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C :=
  splitModelAt 6 size geo rank P model

theorem framedCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2≤T →
      (∀ d, integralWidth (F.coeff d : K) T) →
      let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → pencilCase f 6 Pencil.regular →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm : ℝ)≤T^D ∧
        ∀ (k : Type) [Field k] [Fintype k] (ρ : 𝓞 K →+* k),ρ z≠0 → 6<ringChar k →
          let G := map ρ F
          ∃ (H : Poly k 8) (L : Vec k n →ₗ[k] Vec k 8) (J : Vec k 8 →ₗ[k] Vec k n) (P : Pencil k 6),
            (∀ y,L (J y)=y) ∧ G=linearPullback L H ∧ geoForm 3 H ∧ effective H=8 ∧
            P.regular ∧ P.minRank 3 ∧ (∀ t,t≠0 → 3≤(MovingEightPair.geometricMember P t).rank) ∧
            ∀ x t,eval (Fin.append x t) H=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C :=
  framedCertificateAt 6 (by decide) K n

theorem framedCertificateWithGeometry (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2≤T →
      (∀ d, integralWidth (F.coeff d : K) T) →
      let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → pencilCase f 6 Pencil.regular →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm : ℝ)≤T^D ∧
        ∀ (k : Type) [Field k] [Fintype k] (ρ : 𝓞 K →+* k),ρ z≠0 → 6<ringChar k →
          let G := map ρ F
          geoForm 3 G ∧ effective G=8 ∧ geoModel (geometric G) ∧
          ∃ (H : Poly k 8) (L : Vec k n →ₗ[k] Vec k 8) (J : Vec k 8 →ₗ[k] Vec k n) (P : Pencil k 6),
            (∀ y,L (J y)=y) ∧ G=linearPullback L H ∧ geoForm 3 H ∧ effective H=8 ∧
            P.regular ∧ P.minRank 3 ∧ (∀ t,t≠0 → 3≤(MovingEightPair.geometricMember P t).rank) ∧
            ∀ x t,eval (Fin.append x t) H=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C :=
  framedCertificateWithGeometryAt 6 (by decide) K n

end DimensionGrowth.SixRegular
