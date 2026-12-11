/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseZeroCentreTotal

/-! The entire marked zero-centre contribution has at most one scalar U.
Its trace is exactly one original `Claim.cubicRatio` trace in the two or three essential
variables, with the two deleted ratios retained as the only cuts. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] {n m d : ℕ}

theorem planeBase_zeroCentreTrace
    (T : ((k × Vec k m) × ((k × Vec k m) × Vec k d)) ≃ₗ[k] Vec k n)
    (F : Poly k n) (hom : F.IsHomogeneous 3) (C : Poly k m) (hC : C.IsHomogeneous 3)
    (G : Mat k d) (Y : Dual k (Vec k n))
    (block : ∀ a (y : k) z u,Y (T (a,(y,z),u))=y ∧ eval (T (a,(y,z),u)) F=
      y*(a.1*y+a.2 ⬝ᵥ z+(2:k)⁻¹*(u ⬝ᵥ G *ᵥ u))+eval z C)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h w : Vec k n) :
    let J := planeBaseBoundaryFrame T
    let U := -dot w (T ((1,0),(0,0),0))/(Y h)^2
    let v := w+U • gradientAt F h
    let κ := 2*U*eval h F+dot w h
    scalarPiece ψ F {x | Y x≠0} (fun _ x b r ↦ b*r*(b+r)≠0 ∧ Y (x+(r/(b+r)) • h)=0) h w =
      if U≠0 ∧ Y h≠0 ∧ planeBaseZeroFree J v=0 then
        (Fintype.card k:ℂ)⁻¹^2*(Fintype.card ((k × Vec k m) × Vec k d):ℂ)*
          ψ (U*eval h F)*extensionSum (ratioPhase C U) (Algebra.ofId k (Alg k)) ψ
          (Fin.snoc (planeBaseZeroSpatial J v) κ) else 0 := by
  classical
  intro J U v κ
  let S (s : k) := scalarPiece ψ F {x | Y x≠0}
    (fun _ x b r ↦ b*r*(b+r)≠0 ∧ b*r/(b+r)=s ∧ Y (x+(r/(b+r)) • h)=0) h w
  have mark (a : (k × Vec k m) × Vec k d) (y : k) (z : Vec k m) : Y (J (a,y,z))=y := (block ..).1
  have boundary (a : (k × Vec k m) × Vec k d) (z : Vec k m) : eval (J (a,0,z)) F=eval z C := by
    change eval (T (a.1,(0,z),a.2)) F=_
    simpa only [zero_mul,zero_add] using (block a.1 0 z a.2).2
  have atZero : S 0=0 := by
    unfold S scalarPiece phaseSum
    have reject (b r : k) : b*r*(b+r)≠0 → b*r/(b+r)≠0 := fun h ↦
      div_ne_zero (mul_ne_zero_iff.mp h).1 (mul_ne_zero_iff.mp h).2
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro r _
    apply Finset.sum_eq_zero
    intro x _
    exact ite_eq_right fun (on : appendMask {x | Y x≠0} h x ∧ _) ↦ reject b r on.2.1 on.2.2.1
  have fixed (s : k) (ns : s≠0) := planeBase_zeroCentreRatio J Y mark F hom C boundary ψ nt h w s ns
  have only (s : k) (live : Y h≠0) (station : planeBaseZeroFree J (w+s • gradientAt F h)=0) : s=U := by
    let e := T ((1,0),(0,0),0)
    have z : dot (w+s • gradientAt F h) e=0 := DFunLike.congr_fun station (((1:k),0),0)
    have deriv : dot (gradientAt F h) e=(Y h)^2 := planeBase_headDerivative T F hom C hC G Y block h
    change (w+s • gradientAt F h) ⬝ᵥ e=0 at z
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul,show gradientAt F h ⬝ᵥ e=(Y h)^2 from deriv] at z
    apply (eq_div_iff (pow_ne_zero 2 live)).mpr
    change s*(Y h)^2 = -(w ⬝ᵥ e)
    linear_combination z
  rw [planeBase_zeroCentrePartition]
  change ∑ s : k,S s=_
  rw [Finset.sum_eq_single U]
  · by_cases nu : U=0
    · rw [nu,atZero];simp
    · rw [show S U=_ from fixed U nu]
      by_cases on : Y h≠0 ∧ planeBaseZeroFree J v=0
      · simp [nu,on.1,on.2,v,κ] at *
      · simp [nu,on,v]
  · intro s _ diff
    by_cases zero : s=0
    · exact zero ▸ atZero
    · have reject : ¬(Y h≠0 ∧ planeBaseZeroFree J (w+s • gradientAt F h)=0) := fun on ↦ diff (only s on.1 on.2)
      rw [show S s=_ from fixed s zero];simp [reject]
  · simp

end DimensionGrowth
