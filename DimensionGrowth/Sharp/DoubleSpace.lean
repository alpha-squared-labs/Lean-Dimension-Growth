/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.DoubleModel
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalCubicDoubleSpace
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugatePlanePair
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Tactic

/-! Descent of the double space and the joint determinant estimate. -/
@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth
namespace SharpDouble
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem descend (F : Poly K (n+2)) (geo : geoForm 3 F) (codim : singularCodim F 1)
    (hi : 5 ≤ effective F) :
    ∃ S : Submodule K (Vec K (n+2)), finrank K S = n ∧
      (S : Set _) ⊆ singularCone F ∧ (baseSpace S : Set _) = singularCone (geometric F) := by
  obtain ⟨d,h,hd⟩ := codim
  have hdn : d = n := by omega
  subst d
  have hom : (geometric F).IsHomogeneous 3 := geo.1.map _
  obtain ⟨U,rank,sub⟩ := divisorialCubic_doubleSpace hom geo.2 h
  obtain ⟨M⟩ := pencil hom (congrArg (· + 2) rank) sub
  have large : 5 ≤ effective (geometric F) := by
    rw [geometric,effective_baseChange]; exact hi
  have eq := M.intrinsic hom (congrArg (· + 2) rank) large sub
  have fixed (σ : Alg K ≃ₐ[K] Alg K) (P : Poly K (n+2)) (x : Vec (Alg K) (n+2)) :
      eval (extendVec σ.toRingHom x) (geometric P) = σ (eval x (geometric P)) := by
    have same : MvPolynomial.map σ.toRingHom (geometric P) = geometric P := by
      rw [geometric,MvPolynomial.map_map]
      exact congrArg (fun φ : K →+* Alg K ↦ MvPolynomial.map φ P) (RingHom.ext σ.commutes)
    have t := MvPolynomial.map_eval σ.toRingHom x (geometric P)
    rw [same] at t
    exact t.symm
  have stable (σ : Alg K ≃ₐ[K] Alg K) (x) (hx : x ∈ U) : extendVec σ.toRingHom x ∈ U := by
    obtain ⟨zero,ds⟩ := sub hx
    refine eq.ge ⟨(fixed σ F x).trans ((congrArg σ zero).trans σ.map_zero),fun i ↦ ?_⟩
    have der : pderiv i (geometric F)=geometric (pderiv i F) := pderiv_map ..
    rw [der,fixed,←der,ds,map_zero]
  have base := baseSpace_of_galoisStable U (by
    intro σ
    exact Set.Subset.antisymm (by rintro _ ⟨x,hx,rfl⟩; exact stable σ x hx)
      (fun x hx ↦ ⟨_,stable σ.symm x hx,funext fun i ↦ σ.apply_symm_apply (x i)⟩))
  let S := planeFieldPoints K U
  refine ⟨S,(baseSpace_finrank S).symm.trans ((congrArg (fun V : Submodule (Alg K) (Vec (Alg K) (n+2)) ↦ finrank (Alg K) V) base).trans rank),
    ?_,(congrArg SetLike.coe base).trans eq⟩
  intro x hx
  let ι := algebraMap K (Alg K)
  obtain ⟨hz,ds⟩ := sub (show extendVec ι x ∈ U from hx)
  constructor
  · exact ι.injective ((MvPolynomial.map_eval ι x F).trans (hz.trans (map_zero _).symm))
  · intro i
    apply ι.injective
    rw [map_eval,map_zero,←pderiv_map]
    exact ds i

omit [CharZero K] in
theorem coeKernel (F : Poly K n) : (kernelSpace F : Set _) = vertex F := by
  rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq]

end SharpDouble
open SharpDouble

def Claim.cubicDoubleSpace : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), ∃ C ≥ (1:ℝ),
    ∀ F : Poly K (m+2), geoForm 3 F → singularCodim F 1 → 5 ≤ effective F →
    effective F = 5 ∧ ∃ S : Submodule K (Vec K (m+2)), finrank K S = m ∧
      (S : Set _) ⊆ singularCone F ∧ (baseSpace S : Set _) = singularCone (geometric F) ∧
      Nonempty (SharpDouble.Pencil F S) ∧ planeHeight S ^ 2 * planeHeight (kernelSpace F) ≤ C * coeffHeight F ^ 3

theorem Result.cubicDoubleSpace : Claim.cubicDoubleSpace := by
  intro K _ _ m
  obtain ⟨C,hc,det⟩ := doubleSpace_determinantHeight K (m+2)
  refine ⟨C,hc,?_⟩
  intro F geo codim hi
  obtain ⟨S,dim,sing,base⟩ := descend F geo codim hi
  obtain ⟨M⟩ := pencil geo.1 (congrArg (· + 2) dim) sing
  obtain ⟨rk,onto,kern⟩ := M.rank geo.1 (congrArg (· + 2) dim) hi
  refine ⟨rk,S,dim,sing,base,⟨M⟩,?_⟩
  have V (x) : x ∈ kernelSpace F ↔ x ∈ S ∧ M.D x = 0 := by
    change x ∈ (kernelSpace F : Set _) ↔ _
    rw [coeKernel,←kern]
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨s.property,hs⟩
    · exact fun h ↦ ⟨⟨x,h.1⟩,h.2,rfl⟩
  have est := det F S S (kernelSpace F) M.L.toMatrix' M.D.toMatrix' geo.1 (by omega)
    (by simpa only [←Matrix.coe_mulVecLin,LinearMap.mulVecLin_toMatrix'] using M.onto)
    (by rw [LinearMap.mulVecLin_toMatrix',M.ker])
    (by simpa only [LinearMap.toMatrix'_mulVec] using onto)
    (by simpa only [LinearMap.toMatrix'_mulVec] using V)
    (by simpa only [LinearMap.toMatrix'_mulVec] using M.value)
  have pos : 0 < planeHeight S := Height.mulHeight_pos _
  apply le_of_mul_le_mul_right _ pos
  exact le_trans (le_of_eq (by ring)) est

end DimensionGrowth
