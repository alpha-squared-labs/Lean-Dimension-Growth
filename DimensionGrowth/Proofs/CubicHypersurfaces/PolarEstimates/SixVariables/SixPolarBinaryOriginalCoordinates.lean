/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryOppositeSupport
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixNonopposite
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointFreePhase

/-! Linear coordinates on the original twenty-dimensional parameter
space recording the two displacements and all three frequency blocks. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k]

theorem opposite_parameterCoordinates (e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3))) :
    ∃ L : Vec k 20 →ₗ[k] Vec k 20, Function.Surjective L ∧ ∀ s : Vec k (10+10),
      let shift := e (front s)
      let v := normalCovector e (back s)
      let l := tangentCovector e (back s)
      L s=Fin.append (Fin.append (Fin.append (back (m:=2) shift.2) (front (m:=2) shift.2)) (Fin.append v (front (m:=2) l)))
        (Fin.append shift.1 (back (m:=2) l)) := by
  let hd (m n : ℕ) := (LinearMap.fst k (Vec k m) (Vec k n)).comp (splitEndpointCoordinates k m n).toLinearMap
  let tl (m n : ℕ) := (LinearMap.snd k (Vec k m) (Vec k n)).comp (splitEndpointCoordinates k m n).toLinearMap
  let join {m n : ℕ} (A : Vec k 20 →ₗ[k] Vec k m) (B : Vec k 20 →ₗ[k] Vec k n) :=
    (splitEndpointCoordinates k m n).symm.toLinearMap.comp (A.prod B)
  let E := e.toLinearMap.comp (hd 10 10)
  let D := (endpointDualCoordinates e).toLinearMap.comp (tl 10 10)
  let h₀ := (LinearMap.fst k _ _).comp E
  let h₁ := (LinearMap.snd k _ _).comp E
  let v₀ := (LinearMap.fst k _ _).comp D
  let v₁ := (LinearMap.snd k _ _).comp D
  let L := join (join (join ((tl 2 3).comp h₁) ((hd 2 3).comp h₁)) (join v₀ ((hd 2 3).comp v₁))) (join h₀ ((tl 2 3).comp v₁))
  refine ⟨L,?_,fun _ ↦ rfl⟩
  intro y
  let h := front (m:=12) (n:=8) y
  let l := back (m:=12) (n:=8) y
  let p := front (m:=3) (n:=2) (front (m:=5) (n:=7) h)
  let w := back (m:=3) (n:=2) (front (m:=5) (n:=7) h)
  let v := front (m:=5) (n:=2) (back (m:=5) (n:=7) h)
  let z := back (m:=5) (n:=2) (back (m:=5) (n:=7) h)
  let d := front (m:=5) (n:=3) l
  let f := back (m:=5) (n:=3) l
  obtain ⟨x,hx⟩ := e.surjective (d,Fin.append w p)
  obtain ⟨a,ha⟩ := (endpointDualCoordinates e).surjective (v,Fin.append z f)
  refine ⟨Fin.append x a,?_⟩
  have readH : E (Fin.append x a)=(d,Fin.append w p) := by
    change e (front (Fin.append x a))=_
    rwa [show front (Fin.append x a)=x from funext (Fin.append_left x a)]
  have readD : D (Fin.append x a)=(v,Fin.append z f) := by
    change endpointDualCoordinates e (back (Fin.append x a))=_
    rwa [show back (Fin.append x a)=a from funext (Fin.append_right x a)]
  change Fin.append (Fin.append (Fin.append (back (m:=2) (E _).2) (front (m:=2) (E _).2))
    (Fin.append (D _).1 (front (m:=2) (D _).2))) (Fin.append (E _).1 (back (m:=2) (D _).2))=_
  rw [readH,readD]
  have left {m n : ℕ} (a : Vec k m) (b : Vec k n) : front (Fin.append a b)=a := funext (Fin.append_left a b)
  have right {m n : ℕ} (a : Vec k m) (b : Vec k n) : back (Fin.append a b)=b := funext (Fin.append_right a b)
  simp only [left,right]
  have merge {m n : ℕ} (s : Vec k (m+n)) : Fin.append (front (m:=m) s) (back (m:=m) s)=s := Fin.append_castAdd_natAdd
  change Fin.append (Fin.append (Fin.append p w) (Fin.append v z)) (Fin.append d f)=y
  simp only [p,w,v,z,d,f,h,l,merge]

end DimensionGrowth.SixPolarBinaryModel
