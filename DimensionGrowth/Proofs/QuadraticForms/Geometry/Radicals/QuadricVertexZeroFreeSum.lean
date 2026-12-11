/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricVertexZeroScalar

/-! The zero centre with vanishing tangential gradient, summed over all
nonzero scales in the original residue field. -/
@[expose] public noncomputable section
open Module MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.QuadricVertexZero
variable {k : Type} [Field k] [Fintype k] {n N : ℕ}

def freePiece (ψ : AddChar k ℂ) (F : Poly k n)
    (T : (Vec k N × (k × Vec k 3)) ≃ₗ[k] Vec k n) (Y : Dual k (Vec k n)) (h w : Vec k n) : ℂ :=
  if planeBaseZeroFree T (gradientAt F h)=0 then piece ψ F Y h w else 0

theorem unique_add_free (ψ : AddChar k ℂ) (F : Poly k n)
    (T : (Vec k N × (k × Vec k 3)) ≃ₗ[k] Vec k n) (Y : Dual k (Vec k n)) (h w : Vec k n) :
    uniquePiece ψ F T Y h w+freePiece ψ F T Y h w=piece ψ F Y h w := by
  by_cases zero : planeBaseZeroFree T (gradientAt F h)=0 <;> simp [freePiece,uniquePiece,zero]

def scaleTerm (ψ : AddChar k ℂ) (F : Poly k n) (Y : Dual k (Vec k n)) (h w : Vec k n) (u : k) : ℂ :=
  scalarPiece ψ F {x | Y x≠0}
    (fun _ x b r ↦ b*r*(b+r)≠0 ∧ b*r/(b+r)=u ∧ Y (x+(r/(b+r)) • h)=0) h w

theorem partition_scales (ψ : AddChar k ℂ) (F : Poly k n) (Y : Dual k (Vec k n)) (h w : Vec k n) :
    piece ψ F Y h w=∑ u : k,scaleTerm ψ F Y h w u := planeBase_zeroCentrePartition .. 

theorem scaleTerm_zero (ψ : AddChar k ℂ) (F : Poly k n) (Y : Dual k (Vec k n)) (h w : Vec k n) :
    scaleTerm ψ F Y h w 0=0 := by
  unfold scaleTerm scalarPiece phaseSum
  apply mul_eq_zero_of_right
  apply sum_eq_zero;intro b _
  apply sum_eq_zero;intro r _
  apply sum_eq_zero;intro x _
  exact ite_eq_right fun (on : appendMask {x | Y x≠0} h x ∧ _) ↦
    (div_ne_zero (mul_ne_zero_iff.mp on.2.1).1 (mul_ne_zero_iff.mp on.2.1).2) on.2.2.1

theorem scaleTerm_factor [NeZero (2:k)] [NeZero (3:k)] (T : (Vec k N × (k × Vec k 3)) ≃ₗ[k] Vec k n)
    (Y : Dual k (Vec k n)) (marked : ∀ a y z,Y (T (a,y,z))=y) (F : Poly k n) (hom : F.IsHomogeneous 3)
    (C : Poly k 3) (boundary : ∀ a z,eval (T (a,0,z)) F=eval z C) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (h w : Vec k n) (u : k) (wide : 2≤N) (live : scaleTerm ψ F Y h w u≠0) :
    u≠0 ∧ Y h≠0 ∧ planeBaseZeroFree T (w+u • gradientAt F h)=0 ∧
      ‖scaleTerm ψ F Y h w u‖=residueSize k^(N-2)*
        ‖extensionSum (ratioPhase C u) (Algebra.ofId k (Alg k)) ψ
          (Fin.snoc (planeBaseZeroSpatial T (w+u • gradientAt F h)) (2*u*eval h F+dot w h))‖ := by
  have nu : u≠0 := by rintro rfl;exact live (scaleTerm_zero ..)
  have fixed := planeBase_zeroCentreRatio T Y marked F hom C boundary ψ nt h w u nu
  change scaleTerm ψ F Y h w u=_ at fixed
  have on : Y h≠0 ∧ planeBaseZeroFree T (w+u • gradientAt F h)=0 := by
    by_contra off
    exact live (by rw [fixed,ite_eq_right off,zero_mul,zero_mul])
  refine ⟨nu,on.1,on.2,?_⟩
  rw [fixed,ite_eq_left on,norm_mul,norm_mul,norm_mul,norm_pow,norm_inv,
    Complex.norm_natCast,Complex.norm_natCast,AddChar.norm_apply,mul_one]
  congr 1
  let q := (Fintype.card k:ℝ)
  have nq : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [show Fintype.card (Vec k N)=(Fintype.card k)^N by simp [Vec],Nat.cast_pow]
  change q⁻¹^2*q^N=q^(N-2)
  conv_lhs => rw [show N=N-2+2 by omega,pow_add]
  field_simp

theorem freePiece_station [NeZero (2:k)] [NeZero (3:k)] (T : (Vec k N × (k × Vec k 3)) ≃ₗ[k] Vec k n)
    (Y : Dual k (Vec k n)) (marked : ∀ a y z,Y (T (a,y,z))=y) (F : Poly k n) (hom : F.IsHomogeneous 3)
    (C : Poly k 3) (boundary : ∀ a z,eval (T (a,0,z)) F=eval z C) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (h w : Vec k n) (wide : 2≤N) (live : freePiece ψ F T Y h w≠0) :
    Y h≠0 ∧ planeBaseZeroFree T (gradientAt F h)=0 ∧ planeBaseZeroFree T w=0 := by
  by_cases dead : planeBaseZeroFree T (gradientAt F h)=0
  swap
  · exact (live (ite_eq_right dead)).elim
  have existsU : ∃ u,scaleTerm ψ F Y h w u≠0 := by
    by_contra! all
    apply live
    rw [freePiece,ite_eq_left dead,partition_scales,Finset.sum_eq_zero (fun u _ ↦ all u)]
  obtain ⟨u,alive⟩ := existsU
  obtain ⟨_,hy,station,_⟩ := scaleTerm_factor T Y marked F hom C boundary ψ nt h w u wide alive
  refine ⟨hy,dead,?_⟩
  apply LinearMap.ext
  intro a
  have s := DFunLike.congr_fun station a
  have z := DFunLike.congr_fun dead a
  change (w+u • gradientAt F h) ⬝ᵥ T (a,0)=0 at s
  change gradientAt F h ⬝ᵥ T (a,0)=0 at z
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,z,mul_zero,add_zero] at s
  exact s

theorem freePiece_bound [NeZero (2:k)] [NeZero (3:k)] (T : (Vec k N × (k × Vec k 3)) ≃ₗ[k] Vec k n)
    (Y : Dual k (Vec k n)) (marked : ∀ a y z,Y (T (a,y,z))=y) (F : Poly k n) (hom : F.IsHomogeneous 3)
    (C : Poly k 3) (boundary : ∀ a z,eval (T (a,0,z)) F=eval z C) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (h w : Vec k n) (wide : 2≤N) (A : ℝ) (pos : 0≤A) (β : ℝ)
    (each : ∀ u,scaleTerm ψ F Y h w u≠0 →
      ‖extensionSum (ratioPhase C u) (Algebra.ofId k (Alg k)) ψ
        (Fin.snoc (planeBaseZeroSpatial T (w+u • gradientAt F h)) (2*u*eval h F+dot w h))‖≤A*residueSize k^β) :
    ‖freePiece ψ F T Y h w‖≤A*residueSize k^((N-2:ℕ)+β+1) := by
  let q := residueSize k
  have pq : 0<q := by unfold q residueSize;exact_mod_cast Fintype.card_pos (α:=k)
  have bd : 0≤A*q^((N-2:ℕ)+β+1) := mul_nonneg pos (Real.rpow_nonneg pq.le _)
  by_cases dead : planeBaseZeroFree T (gradientAt F h)=0
  swap
  · rw [freePiece,ite_eq_right dead,norm_zero];exact bd
  rw [freePiece,ite_eq_left dead,partition_scales]
  calc
    _ ≤ ∑ u : k,‖scaleTerm ψ F Y h w u‖ := norm_sum_le .. 
    _ ≤ ∑ _u : k,q^(N-2)*(A*q^β) := by
      apply Finset.sum_le_sum;intro u _
      by_cases live : scaleTerm ψ F Y h w u≠0
      · rw [(scaleTerm_factor T Y marked F hom C boundary ψ nt h w u wide live).2.2.2]
        exact mul_le_mul_of_nonneg_left (each u live) (pow_nonneg pq.le _)
      · rw [not_ne_iff.mp live,norm_zero]
        exact mul_nonneg (pow_nonneg pq.le _) (mul_nonneg pos (Real.rpow_nonneg pq.le _))
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      change q*(q^(N-2)*(A*q^β))=A*q^((N-2:ℕ)+β+1)
      rw [Real.rpow_add pq,Real.rpow_add pq,Real.rpow_one,Real.rpow_natCast]
      ring

end DimensionGrowth.QuadricVertexZero
