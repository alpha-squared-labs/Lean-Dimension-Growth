/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseZeroCentreTrace
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Reconstruction of the original Fourier covector from the `Claim.cubicRatio` covector.
The sole inversion is the first normal displacement, nonzero on both endpoint
masks at zero centre. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k X : Type} [Field k] [AddCommGroup X] [Module k X] {m n : ℕ}

theorem planeBase_zeroFrequencyCoordinates (J : (X × (k × Vec k m)) ≃ₗ[k] Vec k n)
    (v : Vec k n) (station : planeBaseZeroFree J v=0) (a : X) (y : k) (z : Vec k m) :
    dot v (J (a,y,z))=dot v (J (0,(1:k),0))*y+dot (planeBaseZeroSpatial J v) z := by
  let A := (dotProductEquiv k (Fin n) v).comp J.toLinearMap
  have split : (a,y,z)=(a,(0:k),z)+y • (0,(1:k),(0:Vec k m)) := by ext <;> simp
  change A (a,y,z)=_
  rw [split,map_add,map_smul]
  change dot v (J (a,0,z))+y*dot v (J (0,(1:k),0))=_
  rw [planeBase_zeroBoundaryFrequency,station,LinearMap.zero_apply,zero_add]
  ring

/-- Whenever the original stationary condition holds, the one remaining
coefficient is determined by the original ratio frequency kappa. -/
theorem planeBase_zeroFrequencyReconstruct (J : (X × (k × Vec k m)) ≃ₗ[k] Vec k n)
    (Y : Dual k (Vec k n)) (Z : Vec k n →ₗ[k] Vec k m)
    (coord : ∀ a y z,(Y.prod Z) (J (a,y,z))=(y,z))
    (F : Poly k n) (hom : F.IsHomogeneous 3) (h w : Vec k n) (U : k) (live : Y h≠0)
    (station : planeBaseZeroFree J (w+U • gradientAt F h)=0) :
    let l := planeBaseZeroSpatial J (w+U • gradientAt F h)
    let κ := 2*U*eval h F+dot w h
    let eta := (κ+U*eval h F-dot l (Z h))/(Y h)
    ∀ x, dot w x = -U*dot (gradientAt F h) x+eta*Y x+dot l (Z x) := by
  intro l κ c
  let v := w+U • gradientAt F h
  let η := dot v (J (0,(1:k),0))
  have read (x : Vec k n) : dot v x=η*Y x+dot l (Z x) := by
    obtain ⟨⟨a,⟨y,z⟩⟩,rfl⟩ := J.surjective x
    rw [show Y (J (a,y,z))=y from congrArg Prod.fst (coord a y z),
      show Z (J (a,y,z))=z from congrArg Prod.snd (coord a y z)]
    exact planeBase_zeroFrequencyCoordinates J v station a y z
  have freq (x : Vec k n) : dot v x=dot w x+U*dot (gradientAt F h) x := by
    change (w+U • gradientAt F h) ⬝ᵥ x=_
    rw [add_dotProduct,smul_dotProduct];rfl
  have euler : dot (gradientAt F h) h=3*eval h F := by
    rw [show dot (gradientAt F h) h=dot h (gradientAt F h) from dotProduct_comm ..]
    simpa only [gradientAt,dot,map_sum,map_mul,eval_X,map_nsmul,nsmul_eq_mul,Nat.cast_ofNat,map_ofNat]
      using congrArg (eval h) hom.sum_X_mul_pderiv
  have head := read h
  rw [freq,euler] at head
  have eq : η=c := by
    apply (eq_div_iff live).mpr
    dsimp only [κ]
    linear_combination -head
  intro x
  have row := read x
  rw [freq,eq] at row
  linear_combination row

end DimensionGrowth
