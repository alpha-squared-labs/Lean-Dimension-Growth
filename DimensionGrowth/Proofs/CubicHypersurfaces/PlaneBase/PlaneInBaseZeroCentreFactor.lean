/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseRatioCubeClasses
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseZeroFrequencies

/-! On each nonzero Fourier coefficient, recover a ground-field parameter
for the geometric support of a single fixed cube class. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem planeBase_zeroCentreFactor {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] {m : ℕ}
    (branch : m=2 ∨ m=3) (F : Poly k 8) (hom : F.IsHomogeneous 3)
    (C : Poly k m) (hC : C.IsHomogeneous 3) (G : Mat k (6-2*m))
    (T : ((k × Vec k m) × ((k × Vec k m) × Vec k (6-2*m))) ≃ₗ[k] Vec k 8) (Y : Dual k (Vec k 8))
    (block : ∀ a (y : k) z u,Y (T (a,(y,z),u))=y ∧ eval (T (a,(y,z),u)) F=
      y*(a.1*y+a.2 ⬝ᵥ z+(2:k)⁻¹*(u ⬝ᵥ G *ᵥ u))+eval z C)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (t : Fin 3 → k)
    (classes : ∀ U : k,U≠0 → ∃ i : Fin 3,∃ s : k,s≠0 ∧ U=t i*s^3) :
    ∃ Z : Vec k 8 →ₗ[k] Vec k m, ∀ x : Vec k (8+8),
      let h := front (n:=8) x
      let w := back (m:=8) x
      let V := scalarPiece ψ F {x | Y x≠0} (fun h x b r ↦ b*r*(b+r)≠0 ∧ Y (x+(r/(b+r)) • h)=0) h w
      V=0 ∨ ∃ (l : Vec k m) (κ s : k) (i : Fin 3),Y h≠0 ∧
        (∀ z,dot w z = -(t i*s^3)*dot (gradientAt F h) z+
          ((κ+(t i*s^3)*eval h F-s*dot l (Z h))/(Y h))*Y z+s*dot l (Z z)) ∧
        ‖V‖=residueSize k^(5-m)*‖extensionSum (ratioPhase C (t i)) (Algebra.ofId k (Alg k)) ψ (Fin.snoc l κ)‖ := by
  classical
  let J := planeBaseBoundaryFrame T
  let Z := (LinearMap.snd k k (Vec k m)).comp ((LinearMap.snd k _ _).comp J.symm.toLinearMap)
  have coord (a) (y : k) (z : Vec k m) : (Y.prod Z) (J (a,y,z))=(y,z) := by
    apply Prod.ext
    · exact (block ..).1
    · change (J.symm (J (a,y,z))).2.2=z
      rw [J.symm_apply_apply]
  refine ⟨Z,?_⟩
  intro x h w V
  let U := -dot w (T ((1,0),(0,0),0))/(Y h)^2
  let v := w+U • gradientAt F h
  let l := planeBaseZeroSpatial J v
  let κ := 2*U*eval h F+dot w h
  have trace := planeBase_zeroCentreTrace T F hom C hC G Y block ψ nt h w
  change V=(if U≠0 ∧ Y h≠0 ∧ planeBaseZeroFree J v=0 then _ else 0) at trace
  by_cases on : U≠0 ∧ Y h≠0 ∧ planeBaseZeroFree J v=0
  · obtain ⟨i,s,unit,eq⟩ := classes U on.1
    refine Or.inr ⟨s⁻¹ • l,κ,s,i,on.2.1,?_,?_⟩
    · have reconstructed := planeBase_zeroFrequencyReconstruct J Y Z coord F hom h w U on.2.1 on.2.2
      have cancel (z : Vec k m) : s*dot (s⁻¹ • l) z=dot l z := by
        change s*((s⁻¹ • l) ⬝ᵥ z)=l ⬝ᵥ z
        rw [smul_dotProduct,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ unit,one_mul]
      intro z
      rw [←eq,cancel,cancel]
      exact reconstructed z
    · rw [ite_eq_left on] at trace
      rw [trace,norm_mul,norm_mul,norm_mul,norm_pow,norm_inv,Complex.norm_natCast,Complex.norm_natCast,
        AddChar.norm_apply,mul_one]
      have same := planeBase_ratioCubeScale C hC (t i) s unit l κ ψ
      rw [←eq] at same
      change _*‖extensionSum (ratioPhase C U) _ ψ (Fin.snoc l κ)‖=_
      rw [same]
      congr 1
      let q := residueSize k
      have pos : 0<q := by dsimp [q,residueSize]; exact_mod_cast Fintype.card_pos (α:=k)
      have card : (Fintype.card ((k × Vec k m) × Vec k (6-2*m)):ℝ)=q*q^m*q^(6-2*m) := by
        simp [q,residueSize,Vec,Fintype.card_prod]
      change q⁻¹^2*(Fintype.card ((k × Vec k m) × Vec k (6-2*m)):ℝ)=q^(5-m)
      rw [card]
      rcases branch with rfl|rfl <;> norm_num <;> field_simp [pos.ne']
  · exact Or.inl (trace.trans (ite_eq_right on))

end DimensionGrowth
