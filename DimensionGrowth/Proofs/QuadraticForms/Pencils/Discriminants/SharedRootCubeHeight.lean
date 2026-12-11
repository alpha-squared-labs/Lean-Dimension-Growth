/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootCubicSection
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.GeometricNormalFlagModels
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameHeight
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.RelativeHyperplaneTests
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputResidualPolars
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Recovering the common-root plane over the ground field in the
single-span case, and testing its cubic on original integral vectors. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The common binary zero plane descends when the span of the
tangential outputs does. Its defining normal can still be geometric. -/
theorem sharedRootTensor_intermediate_descends {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) {E S T : Submodule (Alg K) (Vec (Alg K) n)} {H : Submodule K (Vec K n)}
    (flag : sharedRootTensorFlag (geometric F) E S T (baseSpace H)) (desc : baseSpace (planeFieldPoints K S)=S) :
    baseSpace (planeFieldPoints K T)=T := by
  have common := sharedRootTensor_commonZeros (hom.map _) flag
  apply baseSpace_of_galoisStable T
  intro σ
  apply congrArg (fun P : Submodule (Alg K) (Vec (Alg K) n) ↦ (P : Set (Vec (Alg K) n)))
    (a₁:=geometricPlaneAction n σ T) (a₂:=T)
  apply Submodule.eq_of_le_of_finrank_eq _ (geometricPlaneAction_finrank σ T)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨xh,van⟩ := (Set.ext_iff.mp common x).mp hx
  apply (Set.ext_iff.mp common _).mpr
  refine ⟨geometricPlaneAction_baseSpace σ H ▸
    (show extendVec σ.toRingHom x∈geometricPlaneAction n σ (baseSpace H) from ⟨x,xh,rfl⟩),?_⟩
  intro u hu
  have stable : geometricPlaneAction n σ S=S := desc ▸ geometricPlaneAction_baseSpace σ (planeFieldPoints K S)
  obtain ⟨s,hs,eq⟩ : u∈geometricPlaneAction n σ S := by rwa [stable]
  have fixed : MvPolynomial.map σ.toRingHom (geometric F)=geometric F := by
    rw [geometric,MvPolynomial.map_map]
    exact congrArg (fun φ : K →+* Alg K ↦ MvPolynomial.map φ F) (RingHom.ext σ.commutes)
  have v := evalPolar_extension σ.toRingHom (geometric F) x s
  have zero : eval x (polar (geometric F) s)=0 := van s hs
  rw [fixed,show extendVec σ.toRingHom s=u from eq,zero,map_zero] at v
  exact v.symm

/-- Evaluating a scalar cube on the tests for a relative hyperplane
recovers the cube of its Plücker height over every fixed number field. -/
theorem relativeCube_height (K : Type) [Field K] [NumberField K] (n m : ℕ) :
    ∃ c ≥ (1:ℝ), ∀ (F : Poly K n) (T : Submodule K (Vec K n)) (a : K) (z : Vec K n →ₗ[K] K),
      F.IsHomogeneous 3 → finrank K (coordinateAnnihilator T)=m → a≠0 → (∃ p∈T, z p≠0) →
      (∀ x∈T, eval x F=a*(z x)^3) →
      planeHeight (T ⊓ z.ker)^3 ≤ c*coeffHeight F*planeHeight T^3 := by
  classical
  obtain ⟨b,hb,tests⟩ := relativeHyperplane_tests K n m
  obtain ⟨q,hq,balance⟩ := cubicFrame_balanceCoefficients K
  obtain ⟨d,hd,estimate⟩ := cubicPolar_width K n
  let c := d*q*b^3
  have hc : 1 ≤ c := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hd hq) (one_le_pow₀ hb)
  refine ⟨c,hc,?_⟩
  intro F T a z hom rk na nz values
  obtain ⟨x,boxes,_,height⟩ := tests T z rk nz
  obtain ⟨u,size⟩ := balance n F
  let G := (u:K) • F
  have hg : G.IsHomogeneous 3 := by simpa only [G,smul_eq_C_mul] using hom.C_mul (u:K)
  let M := c*coeffHeight F*planeHeight T^3
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hc (Height.one_le_mulHeight _)) (one_le_pow₀ (Height.one_le_mulHeight _))
  let scale := (3:K)*u*a
  have nonzero : scale ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) u.ne_zero) na
  have bound (i) : integralWidth (scale*(z (x i))^3) M := by
    have small := (boxes i).2
    have width := mul_nonneg (zero_le_one.trans hb) (show 0 ≤ planeHeight T from (Height.mulHeight_pos _).le)
    have val := estimate G hg (mul_nonneg (zero_le_one.trans hq) (Height.mulHeight_pos _).le)
      width width size _ _ small small
    have euler : eval (x i) (polar G (x i))=3*eval (x i) G := by
      rw [eval_polar_eq_dot_gradient]
      simpa only [dot,gradientAt,dotProduct,map_sum,map_mul,eval_X,map_nsmul,nsmul_eq_mul,Nat.cast_ofNat,map_ofNat]
        using congrArg (eval (x i)) hg.sum_X_mul_pderiv
    rw [euler,show eval (x i) G=(u:K)*eval (x i) F by simp [G,smul_eq_C_mul],values _ (boxes i).1] at val
    rw [show 3*((u:K)*(a*(z (x i))^3))=scale*(z (x i))^3 from by dsimp [scale]; ring] at val
    exact (show d*(q*coeffHeight F)*(b*planeHeight T)^2*(b*planeHeight T)=M from by dsimp [M,c]; ring) ▸ val
  have h := height_of_integralWidth (fun i ↦ scale*(z (x i))^3) hM bound
  change Height.mulHeight (scale • ((z ∘ x)^3)) ≤ M at h
  rwa [Height.mulHeight_smul_eq_mulHeight _ nonzero,Height.mulHeight_pow,height] at h

/-- With a nonzero restricted cubic, the ground-field-normalized
heights satisfy J(S)^3 ≪ H(F) J(T)^3. The three rationality
equalities refer to the actual geometric spaces of the given flag. -/
theorem sharedRootCube_originalHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ c ≥ (1:ℝ), ∀ (F : Poly K n) (A E S T : Submodule (Alg K) (Vec (Alg K) n))
      (H : Submodule K (Vec K n)) (R : ℕ), F.IsHomogeneous 3 →
      normalFlag (geometric F) A S (baseSpace H) R → sharedRootTensorFlag (geometric F) E S T (baseSpace H) →
      (∃ x∈T, eval x (geometric F)≠0) →
      baseSpace (planeFieldPoints K S)=S ∧ baseSpace (planeFieldPoints K A)=A ∧ baseSpace (planeFieldPoints K T)=T ∧
      geometricPlaneHeight K S^3 ≤ c*coeffHeight F*geometricPlaneHeight K T^3 := by
  obtain ⟨c,hc,bound⟩ := relativeCube_height K n 2
  refine ⟨c,hc,?_⟩
  intro F A E S T H R hom normal flag nz
  have singular := sharedRootCube_intrinsicSpan (hom.map _) normal flag nz
  obtain ⟨desc,rad⟩ := intrinsicNormalFlag_descends hom normal singular
  have td := sharedRootTensor_intermediate_descends hom flag desc
  refine ⟨desc,rad,td,?_⟩
  let U := planeFieldPoints K S
  let V := planeFieldPoints K T
  let ι := algebraMap K (Alg K)
  let lift := extendVec (n:=n) ι
  have ds : finrank (Alg K) S=finrank K U := by rw [←desc,baseSpace_finrank]
  have dt : finrank (Alg K) T=finrank K V := by rw [←td,baseSpace_finrank]
  obtain ⟨st,dimS,dimT⟩ := sharedRootTensor_dimensions flag
  rw [ds,dt] at dimS
  rw [dt,baseSpace_finrank] at dimT
  have dh := normal.2.2.1
  rw [baseSpace_finrank] at dh
  have cod : finrank K (coordinateAnnihilator V)=2 := by have := coordinateAnnihilator_rank V; omega
  have uh : V≤H := fun x hx ↦ (show planeFieldPoints K (baseSpace H)=H from planeFieldPoints_extension H) ▸
    (show x∈planeFieldPoints K (baseSpace H) from flag.2.2.1 hx)
  have groundSing := sectionTangentLocus_groundPoints singular
  have common := sharedRootTensor_commonZeros (hom.map _) flag
  have vnon : ∃ x∈V, eval x F≠0 := by
    by_contra! van
    obtain ⟨x,hx,nx⟩ := nz
    exact nx (baseSpace_vanishesOn V F van x (td ▸ hx))
  obtain ⟨a,z,na,ker,⟨p,hp,zp⟩,cube⟩ := cubicRelativeCube hom (show U≤V from fun _ h ↦ st h) dimS
    (fun s hs d hd ↦ ((Set.ext_iff.mp groundSing s).mp hs).2 d (uh hd))
    (fun x hx s hs ↦ by
      apply ι.injective
      rw [map_zero,evalPolar_extension]
      exact ((Set.ext_iff.mp common (lift x)).mp hx).2 (lift s) hs) vnon
  have height := bound F V a z hom cod na ⟨p,hp,zp.trans_ne one_ne_zero⟩ cube
  rw [ker] at height
  rwa [←desc,←td,geometricPlaneHeight_baseSpace,geometricPlaneHeight_baseSpace]

end DimensionGrowth
