/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointFactorOrbit
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.Endpoints.QuadricEndpointDivisorReduction
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.NormalFrameGaloisDescent
import all DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionCentre
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameHeight
import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The product equation of the marked the quadric-span count in effective rank at least ten hyperplanes.
Normalizing one coefficient on the original orbit makes the product itself
descend to the number field. Its balanced integral representative is chosen
before reduction, including at primes where the orbit splits. -/

public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

private theorem orbitNormal_mem {K : Type} [Field K] {n : ℕ}
    (J : Submodule (Alg K) (Vec (Alg K) n)) (w : Vec (Alg K) n)
    (kernel : ∀ x, x ∈ J ↔ w ⬝ᵥ x = 0) (σ : Alg K ≃ₐ[K] Alg K) (x : Vec (Alg K) n) :
    x ∈ geometricPlaneAction n σ J ↔ extendVec σ.toRingHom w ⬝ᵥ x = 0 := by
  obtain ⟨y,rfl⟩ : ∃ y, extendVec σ.toRingHom y = x :=
    ⟨extendVec σ.symm.toRingHom x,funext fun i ↦ σ.apply_symm_apply (x i)⟩
  have inj : Function.Injective (extendVec (n:=n) σ.toRingHom) :=
    fun _ _ h ↦ funext fun i ↦ σ.injective (congrFun h i)
  change (extendVec σ.toRingHom y ∈ extendVec σ.toRingHom '' (J : Set (Vec (Alg K) n))) ↔ _
  rw [inj.mem_set_image]
  change y ∈ J ↔ _
  rw [kernel]
  rw [←show σ (w ⬝ᵥ y) = extendVec σ.toRingHom w ⬝ᵥ extendVec σ.toRingHom y from
    σ.toRingHom.map_dotProduct w y]
  simp

private theorem orbitNormal_rows {K : Type} [Field K] [NumberField K] {n : ℕ}
    (J : Submodule (Alg K) (Vec (Alg K) n)) (dim : finrank (Alg K) J + 1 = n) :
    let T := Set.range (fun σ : Alg K ≃ₐ[K] Alg K ↦ geometricPlaneAction n σ J)
    T.Finite →
    ∃ (D : Poly K n) (w : Fin T.ncard → Vec (Alg K) n),
      D.IsHomogeneous T.ncard ∧ (∃ i, ∀ a, w a i = 1) ∧ geometric D = ∏ a, linForm (w a) ∧
      (∃ e : Fin T.ncard ≃ T, ∀ a x, x ∈ (e a).val ↔ w a ⬝ᵥ x = 0) ∧
      (∀ x, eval x (geometric D) ≠ 0 ↔ ∀ σ : Alg K ≃ₐ[K] Alg K, x ∉ geometricPlaneAction n σ J) := by
  classical
  intro T finite
  have proper : J ≠ ⊤ := by rintro rfl; rw [finrank_top,finrank_fin_fun] at dim; omega
  obtain ⟨f,nonzero,sub⟩ := J.exists_le_ker_of_lt_top proper.lt_top
  have dk := Module.Dual.finrank_ker_add_one_of_ne_zero nonzero
  rw [finrank_fin_fun] at dk
  have ker := Submodule.eq_of_le_of_finrank_eq sub (by omega)
  let v := (dotProductEquiv (Alg K) (Fin n)).symm f
  have nv : v ≠ 0 := (dotProductEquiv (Alg K) (Fin n)).symm.map_ne_zero_iff.mpr nonzero
  obtain ⟨i,ni⟩ : ∃ i, v i ≠ 0 := by contrapose! nv; exact funext nv
  let w := (v i)⁻¹ • v
  have pivot : w i = 1 := inv_mul_cancel₀ ni
  have kernel (x) : x ∈ J ↔ w ⬝ᵥ x = 0 := by
    rw [ker,LinearMap.mem_ker,show w ⬝ᵥ x = (v i)⁻¹ * f x by
      rw [smul_dotProduct]; exact congrArg ((v i)⁻¹ * ·) (DFunLike.congr_fun ((dotProductEquiv _ _).apply_symm_apply f) x)]
    simp [ni]
  let _ := finite.fintype
  choose aut rep using fun U : T ↦ U.property
  let row (U : T) := extendVec (aut U).toRingHom w
  have test (U : T) (x) : x ∈ U.val ↔ row U ⬝ᵥ x = 0 := rep U ▸ orbitNormal_mem J w kernel (aut U) x
  let P := ∏ U : T, linForm (row U)
  have fixed (σ : Alg K ≃ₐ[K] Alg K) : map σ.toRingHom P = P := by
    have actMem (U : T) : geometricPlaneAction n σ U.val ∈ T := by
      refine ⟨(aut U).trans σ,?_⟩
      rw [← rep U]
      apply SetLike.coe_injective
      change _ = extendVec σ.toRingHom '' (extendVec (aut U).toRingHom '' (J : Set (Vec (Alg K) n)))
      rw [Set.image_image]; rfl
    let act (U : T) : T := ⟨_,actMem U⟩
    have inj : Function.Injective act := fun a b eq ↦ Subtype.ext ((geometricPlaneAction n σ).injective
      (congrArg Subtype.val eq))
    let e := Equiv.ofBijective act inj.bijective_of_finite
    have perm (U : T) : extendVec σ.toRingHom (row U) = row (e U) := by
      apply normalizedFlagNormal_unique (i:=i)
      · change σ (aut U (w i)) = 1; simp [pivot]
      · change aut (e U) (w i) = 1; simp [pivot]
      · ext x
        exact (orbitNormal_mem U.val (row U) (test U) σ x).symm.trans (test (e U) x)
    change map σ.toRingHom (∏ U : T, linForm (row U)) = ∏ U : T, linForm (row U)
    rw [map_prod,←e.prod_comp (fun U ↦ linForm (row U))]
    exact Finset.prod_congr rfl fun U _ ↦ by rw [←perm]; simp [linForm,extendVec]
  obtain ⟨D,eq⟩ := fixedPolynomial_descends P fixed
  let e : T ≃ Fin T.ncard := Fintype.equivFinOfCardEq (by rw [←Nat.card_coe_set_eq,Nat.card_eq_fintype_card])
  have product : geometric D = ∏ a, linForm (row (e.symm a)) := eq.trans (e.symm.prod_comp _).symm
  refine ⟨D,fun a ↦ row (e.symm a),?_,⟨i,fun a ↦ by change aut (e.symm a) (w i) = 1; simp [pivot]⟩,product,⟨e.symm,fun a ↦ test _⟩,?_⟩
  · apply IsHomogeneous.of_map (algebraMap K (Alg K)).injective
    rw [←show geometric D = map (algebraMap K (Alg K)) D from rfl,product]
    simpa using IsHomogeneous.prod Finset.univ (fun a ↦ linForm (row (e.symm a))) (fun _ ↦ 1)
      (fun a _ ↦ linForm_hom _)
  · intro x
    rw [eq,show P = ∏ U : T, linForm (row U) from rfl,map_prod,Finset.prod_ne_zero_iff]
    have ev (U : T) : eval x (linForm (row U)) = row U ⬝ᵥ x := by simp [linForm,dotProduct]
    simp only [Finset.mem_univ,true_implies,ev]
    constructor
    · intro h σ hx
      let U : T := ⟨_,⟨σ,rfl⟩⟩
      exact h U ((test U x).mp hx)
    · intro h U hz
      apply h (aut U)
      have idU : geometricPlaneAction n (aut U) J = U.val := rep U
      rw [idU]
      exact (test U x).mpr hz

/-- In the exceptional marked flag the entire orbit is the divisor of one
number-field form of degree one or two. The same balanced integral polynomial
and one common pivot work for all conjugates, before either prime is chosen. -/
theorem quadricEndpoint_integralOrbitEquation (K : Type) [Field K] [NumberField K] :
    ∃ c ≥ (1 : ℝ), ∀ {n : ℕ} {F : Poly K n}, F.IsHomogeneous 3 → effective F = n →
    ∀ {A S : Submodule (Alg K) (Vec (Alg K) n)} {H : Submodule K (Vec K n)},
      normalFlag (geometric F) A S (baseSpace H) 4 → finrank (Alg K) S + 3 = n →
      finrank (Alg K) A = 3 → ∀ J : Submodule (Alg K) (Vec (Alg K) n),
      finrank (Alg K) J + 1 = n → J ≠ baseSpace H →
      (∀ a ∈ A, ∀ x ∈ J, eval x (polar (geometric F) a) = 0) →
      let T := Set.range (fun σ : Alg K ≃ₐ[K] Alg K ↦ geometricPlaneAction n σ J)
      1 ≤ T.ncard ∧ T.ncard ≤ 2 ∧ ∃ (D : Poly K n) (Q : Poly (𝓞 K) n) (u : Kˣ)
        (w : Fin T.ncard → Vec (Alg K) n) (e : Fin T.ncard ≃ T) (i : Fin n),
        (∀ a, w a i = 1) ∧ (∀ a x, x ∈ (e a).val ↔ w a ⬝ᵥ x = 0) ∧
        geometric D = ∏ a, linForm (w a) ∧ Q.IsHomogeneous T.ncard ∧
        Q.totalDegree = T.ncard ∧ map (algebraMap (𝓞 K) K) Q = (u : K) • D ∧
        largeCoefficients ((u : K) • D) (c * coeffHeight D) ∧
        quadricEndpointOpen (geometric F) A (baseSpace H) 4 =
          {x | x ∉ baseSpace H ∧ eval x (geometric (map (algebraMap (𝓞 K) K) Q)) ≠ 0} := by
  obtain ⟨c,one,balance⟩ := cubicFrame_balanceCoefficients K
  refine ⟨c,one,?_⟩
  intro n F hom full A S H flag width radical J jdim off factor T
  obtain ⟨finite,two⟩ := quadricEndpointFactorOrbit_card_le_two hom full flag width radical J jdim off factor
  have pos : 0 < T.ncard := Set.ncard_pos finite |>.mpr (Set.range_nonempty _)
  obtain ⟨D,w,hd,⟨i,pivot⟩,eq,⟨e,kernels⟩,points⟩ := orbitNormal_rows J jdim finite
  have nonzero : D ≠ 0 := by
    intro z
    have t := congrArg (eval (Pi.single i (1 : Alg K))) eq
    simp [z,geometric,linForm,Pi.single_apply,mul_ite,pivot] at t
  obtain ⟨u,size⟩ := balance n D
  have scaled : ((u : K) • D).IsHomogeneous T.ncard := by
    rw [smul_eq_C_mul]; exact hd.C_mul _
  obtain ⟨Q,model,hq,_⟩ := integralFormModel _ scaled
    (one_le_mul_of_one_le_of_one_le one (Height.one_le_mulHeight _)) size
  have qnz : Q ≠ 0 := fun z ↦ (smul_ne_zero u.ne_zero nonzero) (by rw [←model,z,map_zero])
  refine ⟨pos,two,D,Q,u,w,e,i,pivot,kernels,eq,hq,hq.totalDegree qnz,model,size,?_⟩
  rw [quadricEndpointOpen_eq_factorOrbit hom full A (baseSpace H) J radical jdim off factor]
  ext x
  change (_ ∧ ∀ σ : Alg K ≃ₐ[K] Alg K, x ∉ geometricPlaneAction n σ J) ↔ _
  rw [←points x,model,smul_eq_C_mul]
  simp [geometric,u.ne_zero]

end DimensionGrowth
