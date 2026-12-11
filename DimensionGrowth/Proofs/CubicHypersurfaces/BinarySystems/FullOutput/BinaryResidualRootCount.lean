/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.IsotropicPencils.IsotropicPencilBinaryReduction
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRootLines
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceDescendedRadicalCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient

/-! The root directions of the binary perturbation contribute at most
three hyperplane sections in the original number-field box. The binary
coordinates and the roots themselves can be geometric. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Count the pullback of the zeros of a nonzero homogeneous binary
form on a geometrically integral cubic. The counting constant is
uniform in the binary projection, its coefficients and the cubic. -/
theorem cubic_geometricBinaryRootBox (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C>(0:ℝ), ∀ (F : Poly K n) (P : Vec (Alg K) n →ₗ[Alg K] Vec (Alg K) 2)
      (G : Poly (Alg K) 2) (d : ℕ) (B : ℝ), geoForm 3 F → Function.Surjective P →
      0<d → G.IsHomogeneous d → G≠0 → 1≤B →
      CardBound {x∈zeroBox F B | eval (P (extendVec (algebraMap K (Alg K)) x)) G=0}
        (d*(C*B^((n:ℝ)-2))) := by
  classical
  obtain ⟨C,pos,cut⟩ := cubic_geometricHyperplaneBox K n
  refine ⟨C,pos,?_⟩
  intro F P G d B geo onto positive hom nz big
  obtain ⟨S,card,roots⟩ := SixRegular.binary_rootLines positive hom nz
  have rank := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  apply cardBound_of_set_cover (I:=(S:Set (Point (Alg K) 2))) (a:=d)
    ⟨S.finite_toSet,by rw [Set.ncard_coe_finset]; exact_mod_cast card⟩ _
    (fun q ↦ {x∈zeroBox F B | extendVec (algebraMap K (Alg K)) x∈q.val.submodule.comap P})
  · rintro x ⟨hx,van⟩
    obtain ⟨q,hq,line⟩ := (roots _).mp van
    exact ⟨⟨q,hq⟩,hx,line⟩
  · exact mul_nonneg pos.le (Real.rpow_nonneg (zero_le_one.trans big) _)
  · intro q
    apply cut F _ B geo _ big
    have size := quotientComap_finrank P onto q.val.submodule
    rw [q.val.finrank_submodule] at size
    omega

theorem segreBinaryProjection_surjective (k : Type) [Field k] (s : Bool) :
    Function.Surjective (segreBinaryProjection k s) := by
  intro y
  cases s
  · exact ⟨![y 0,y 1,0,0],by funext i; fin_cases i <;> rfl⟩
  · exact ⟨![0,0,y 0,y 1],by funext i; fin_cases i <;> rfl⟩

/-- In every geometric presentation of the nonzero binary Segre family,
the original integral points with zero residual already satisfy the
sharp exponent. This includes the kernel of the binary projection. -/
theorem binaryResidualSegre_rootBox (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C>(0:ℝ), ∀ (F : Poly K n) (s : Bool) (G : Poly (Alg K) 2)
      (L : Vec (Alg K) n →ₗ[Alg K] (Vec (Alg K) 4 × Vec (Alg K) 4)) (B : ℝ),
      geoForm 3 F → Function.Surjective L → G.IsHomogeneous 3 → G≠0 → 1≤B →
      CardBound {x∈zeroBox F B | eval (segreBinaryProjection (Alg K) s
        (L (extendVec (algebraMap K (Alg K)) x)).2) G=0} (C*B^((n:ℝ)-2)) := by
  obtain ⟨C,pos,count⟩ := cubic_geometricBinaryRootBox K n
  refine ⟨3*C,by positivity,?_⟩
  intro F s G L B geo onto hom nz big
  let P := (segreBinaryProjection (Alg K) s).comp ((LinearMap.snd (Alg K) _ _).comp L)
  have sur : Function.Surjective P := (segreBinaryProjection_surjective _ s).comp (Prod.snd_surjective.comp onto)
  simpa only [P,LinearMap.comp_apply,LinearMap.snd_apply,Nat.cast_ofNat,mul_assoc] using
    count F P G 3 B geo sur (by decide) hom nz big

end DimensionGrowth
