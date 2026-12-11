/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricVertexZeroFreeSum

/-! For each active zero-centre scale, its actual ternary ratio-frequency
is transported to a fixed cube-class representative. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.QuadricVertexZero
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] {N n : ℕ}

theorem scaleTerm_cubeWithScalar (T : (Vec k N × (k × Vec k 3)) ≃ₗ[k] Vec k n)
    (Y : Dual k (Vec k n)) (Z : Vec k n →ₗ[k] Vec k 3) (coord : ∀ a y z,(Y.prod Z) (T (a,y,z))=(y,z))
    (F : Poly k n) (hom : F.IsHomogeneous 3) (C : Poly k 3) (ch : C.IsHomogeneous 3)
    (boundary : ∀ a z,eval (T (a,0,z)) F=eval z C) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (t : Fin 3 → k) (classes : ∀ U : k,U≠0 → ∃ i : Fin 3,∃ s : k,s≠0 ∧ U=t i*s^3)
    (h w : Vec k n) (u : k) (wide : 2≤N) (live : scaleTerm ψ F Y h w u≠0) :
    let v := w+u • gradientAt F h
    let κ := 2*u*eval h F+dot w h
    ∃ (l : Vec k 3) (s : k) (i : Fin 3),u=t i*s^3 ∧ Y h≠0 ∧
      (∀ z,dot w z= -(t i*s^3)*dot (gradientAt F h) z+
        ((κ+(t i*s^3)*eval h F-s*dot l (Z h))/(Y h))*Y z+s*dot l (Z z)) ∧
      ‖extensionSum (ratioPhase C u) (Algebra.ofId k (Alg k)) ψ (Fin.snoc (planeBaseZeroSpatial T v) κ)‖=
        ‖extensionSum (ratioPhase C (t i)) (Algebra.ofId k (Alg k)) ψ (Fin.snoc l κ)‖ := by
  intro v κ
  obtain ⟨nu,hy,station,_⟩ := scaleTerm_factor T Y (fun a y z ↦ congrArg Prod.fst (coord a y z)) F hom C boundary ψ nt h w u wide live
  obtain ⟨i,s,ns,eq⟩ := classes u nu
  let l := planeBaseZeroSpatial T v
  refine ⟨s⁻¹ • l,s,i,eq,hy,?_,?_⟩
  · have restore := planeBase_zeroFrequencyReconstruct T Y Z coord F hom h w u hy station
    have cancel (z : Vec k 3) : s*dot (s⁻¹ • l) z=dot l z := by
      change s*((s⁻¹ • l) ⬝ᵥ z)=l ⬝ᵥ z
      rw [smul_dotProduct,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ ns,one_mul]
    intro z;rw [←eq,cancel,cancel];exact restore z
  · have same := planeBase_ratioCubeScale C ch (t i) s ns l κ ψ
    rw [←eq] at same
    exact congrArg norm same

theorem scaleTerm_cube (T : (Vec k N × (k × Vec k 3)) ≃ₗ[k] Vec k n)
    (Y : Dual k (Vec k n)) (Z : Vec k n →ₗ[k] Vec k 3) (coord : ∀ a y z,(Y.prod Z) (T (a,y,z))=(y,z))
    (F : Poly k n) (hom : F.IsHomogeneous 3) (C : Poly k 3) (ch : C.IsHomogeneous 3)
    (boundary : ∀ a z,eval (T (a,0,z)) F=eval z C) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (t : Fin 3 → k) (classes : ∀ U : k,U≠0 → ∃ i : Fin 3,∃ s : k,s≠0 ∧ U=t i*s^3)
    (h w : Vec k n) (u : k) (wide : 2≤N) (live : scaleTerm ψ F Y h w u≠0) :
    let v := w+u • gradientAt F h
    let κ := 2*u*eval h F+dot w h
    ∃ (l : Vec k 3) (s : k) (i : Fin 3),Y h≠0 ∧
      (∀ z,dot w z= -(t i*s^3)*dot (gradientAt F h) z+
        ((κ+(t i*s^3)*eval h F-s*dot l (Z h))/(Y h))*Y z+s*dot l (Z z)) ∧
      ‖extensionSum (ratioPhase C u) (Algebra.ofId k (Alg k)) ψ (Fin.snoc (planeBaseZeroSpatial T v) κ)‖=
        ‖extensionSum (ratioPhase C (t i)) (Algebra.ofId k (Alg k)) ψ (Fin.snoc l κ)‖ := by
  obtain ⟨l,s,i,_,hy,reconstruct,amp⟩ := scaleTerm_cubeWithScalar T Y Z coord F hom C ch boundary ψ nt t classes h w u wide live
  exact ⟨l,s,i,hy,reconstruct,amp⟩

end DimensionGrowth.QuadricVertexZero
