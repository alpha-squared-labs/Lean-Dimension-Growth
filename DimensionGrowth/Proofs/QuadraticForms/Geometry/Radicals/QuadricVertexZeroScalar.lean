/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseRatioCubeClasses
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseZeroFrequencies

/-! On the complement of the free scalar locus, the original masked
zero centre is a single ternary ratio trace in the residue field. -/
@[expose] public noncomputable section
open Module MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.QuadricVertexZero
variable {k : Type} [Field k] [Fintype k] {N n : ℕ}

def piece (ψ : AddChar k ℂ) (F : Poly k n) (Y : Dual k (Vec k n)) (h w : Vec k n) : ℂ :=
  scalarPiece ψ F {x | Y x≠0} (fun _ x b r ↦ b*r*(b+r)≠0 ∧ Y (x+(r/(b+r)) • h)=0) h w

def uniquePiece (ψ : AddChar k ℂ) (F : Poly k n)
    (T : (Vec k N × (k × Vec k 3)) ≃ₗ[k] Vec k n) (Y : Dual k (Vec k n)) (h w : Vec k n) : ℂ :=
  if planeBaseZeroFree T (gradientAt F h)=0 then 0 else piece ψ F Y h w

theorem unique_factor [NeZero (2:k)] [NeZero (3:k)] (T : (Vec k N × (k × Vec k 3)) ≃ₗ[k] Vec k n)
    (Y : Dual k (Vec k n)) (Z : Vec k n →ₗ[k] Vec k 3) (coord : ∀ a y z,(Y.prod Z) (T (a,y,z))=(y,z))
    (F : Poly k n) (hom : F.IsHomogeneous 3) (C : Poly k 3) (ch : C.IsHomogeneous 3)
    (boundary : ∀ a z,eval (T (a,0,z)) F=eval z C) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (t : Fin 3 → k) (classes : ∀ U : k,U≠0 → ∃ i : Fin 3,∃ s : k,s≠0 ∧ U=t i*s^3)
    (h w : Vec k n) (room : 2≤N) :
    uniquePiece ψ F T Y h w=0 ∨ ∃ (l : Vec k 3) (κ s : k) (i : Fin 3),Y h≠0 ∧
      (∀ z,dot w z= -(t i*s^3)*dot (gradientAt F h) z+
        ((κ+(t i*s^3)*eval h F-s*dot l (Z h))/(Y h))*Y z+s*dot l (Z z)) ∧
      ‖uniquePiece ψ F T Y h w‖=residueSize k^(N-2)*‖extensionSum (ratioPhase C (t i)) (Algebra.ofId k (Alg k)) ψ (Fin.snoc l κ)‖ := by
  classical
  by_cases free : planeBaseZeroFree T (gradientAt F h)=0
  · exact Or.inl (ite_eq_left free)
  rw [uniquePiece,ite_eq_right free,piece,planeBase_zeroCentrePartition]
  let D (u : k) := scalarPiece ψ F {x | Y x≠0}
    (fun _ x b r ↦ b*r*(b+r)≠0 ∧ b*r/(b+r)=u ∧ Y (x+(r/(b+r)) • h)=0) h w
  have atZero : D 0=0 := by
    unfold D scalarPiece phaseSum
    apply mul_eq_zero_of_right
    apply sum_eq_zero;intro b _
    apply sum_eq_zero;intro r _
    apply sum_eq_zero;intro x _
    exact ite_eq_right fun (on : appendMask {x | Y x≠0} h x ∧ _) ↦
      (div_ne_zero (mul_ne_zero_iff.mp on.2.1).1 (mul_ne_zero_iff.mp on.2.1).2) on.2.2.1
  have fixed (u : k) (nu : u≠0) := planeBase_zeroCentreRatio T Y
    (fun a y z ↦ congrArg Prod.fst (coord a y z)) F hom C boundary ψ nt h w u nu
  have on (u : k) (live : D u≠0) : u≠0 ∧ Y h≠0 ∧ planeBaseZeroFree T (w+u • gradientAt F h)=0 := by
    have nu : u≠0 := fun eq ↦ live (eq ▸ atZero)
    refine ⟨nu,?_⟩
    by_contra no
    exact live (by rw [show D u=_ from fixed u nu,ite_eq_right no,zero_mul,zero_mul])
  by_cases some : ∃ u,D u≠0
  swap
  · exact Or.inl (sum_eq_zero (fun u _ ↦ not_not.mp (fun nz ↦ some ⟨u,nz⟩)))
  obtain ⟨u,live⟩ := some
  obtain ⟨unit,hy,station⟩ := on u live
  have uniq (s : k) (nonzero : D s≠0) : s=u := by
    by_contra diff
    obtain ⟨a,bad⟩ := DFunLike.ne_iff.mp free
    have fx := DFunLike.congr_fun station a
    have fy := DFunLike.congr_fun (on s nonzero).2.2 a
    change (w+u • gradientAt F h) ⬝ᵥ T (a,0)=0 at fx
    change (w+s • gradientAt F h) ⬝ᵥ T (a,0)=0 at fy
    change gradientAt F h ⬝ᵥ T (a,0)≠0 at bad
    simp only [add_dotProduct,smul_dotProduct,smul_eq_mul] at fx fy
    exact (mul_ne_zero (sub_ne_zero.mpr diff) bad) (by linear_combination fy-fx)
  have only : ∑ s,D s=D u := Finset.sum_eq_single u (fun s _ ne ↦ by_contra (fun nz ↦ ne (uniq s nz))) (by simp)
  change (∑ s,D s)=0 ∨ _
  right
  obtain ⟨i,s,ns,eu⟩ := classes u unit
  let v := w+u • gradientAt F h
  let l := planeBaseZeroSpatial T v
  let κ := 2*u*eval h F+dot w h
  refine ⟨s⁻¹ • l,κ,s,i,hy,?_,?_⟩
  · have rebuild := planeBase_zeroFrequencyReconstruct T Y Z coord F hom h w u hy station
    have cancel (z : Vec k 3) : s*dot (s⁻¹ • l) z=dot l z := by
      change s*((s⁻¹ • l) ⬝ᵥ z)=l ⬝ᵥ z
      rw [smul_dotProduct,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ ns,one_mul]
    intro z;rw [←eu,cancel,cancel];exact rebuild z
  · change ‖∑ s,D s‖=_
    rw [only,show D u=_ from fixed u unit,ite_eq_left ⟨hy,station⟩,norm_mul,norm_mul,norm_mul,norm_pow,norm_inv,
      Complex.norm_natCast,Complex.norm_natCast,AddChar.norm_apply,mul_one]
    have scale := planeBase_ratioCubeScale C ch (t i) s ns l κ ψ
    rw [←eu] at scale
    change _*‖extensionSum (ratioPhase C u) _ ψ (Fin.snoc l κ)‖=_
    rw [scale]
    congr 1
    let q := (Fintype.card k:ℝ)
    have nq : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [show Fintype.card (Vec k N)=(Fintype.card k)^N by simp [Vec],Nat.cast_pow]
    change q⁻¹^2*q^N=q^(N-2)
    conv_lhs => rw [show N=N-2+2 by omega,pow_add]
    field_simp

end DimensionGrowth.QuadricVertexZero
