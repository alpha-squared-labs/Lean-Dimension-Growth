/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalFreeCurveRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalPhysicalTwists
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalPhysicalTwists

/-! The physical nine-frequency family for a common homogeneous
endpoint and barycentre open, including a moving-kernel principal chart. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay RegularRadical
variable {k : Type} [Field k] [Fintype k]

theorem physicalTrace (F : Poly k 9) (M : EndpointOpen k) (O : Set (Vec (Alg k) 2))
    (grid : ∀ t : Vec k 2,geomGrid O t ↔ M.test t)
    (ψ : AddChar k ℂ) (s : Vec k 2) (h w : Vec k 9) (den : s 0+s 1≠0) :
    extensionSum (physicalTwists F O).family (Algebra.ofId k (Alg k)) ψ (Fin.append (Fin.append s h) w)=
      phaseSum ψ {x | appendMask M.mask h x ∧ M.test (back (m:=7) (x+(s 1/(s 0+s 1)) • h))}
        (fun x ↦ s 0*eval x F+s 1*eval (x+h) F+dot w x) := by
  let η := algebraMap k (Alg k)
  let c := s 0+s 1
  have domain (x : Vec k 9) : geomGrid ((physicalTwists F O).domain (extendVec η (Fin.append s h))) x ↔
      appendMask M.mask h x ∧ M.test (back (m:=7) (x+(s 1/c) • h)) := by
    let t := back (m:=7) (n:=2) x
    let p := back (m:=7) (n:=2) h
    have head (i) : front (n:=9) (extendVec η (Fin.append s h)) i=η (s i) := congrArg η (Fin.append_left ..)
    have tail (i) : back (m:=2) (extendVec η (Fin.append s h)) i=η (h i) := congrArg η (Fin.append_right ..)
    have plus : back (m:=7) (n:=2) (extendVec η x+back (m:=2) (extendVec η (Fin.append s h)))=
        extendVec η (t+p) := by
      funext i
      change η (t i)+back (m:=2) (extendVec η (Fin.append s h)) (i.natAdd 7)=η (t i+p i)
      rw [tail,map_add];rfl
    have centre : back (m:=7) (n:=2) ((η (s 0)+η (s 1)) • extendVec η x+η (s 1) • back (m:=2) (extendVec η (Fin.append s h)))=
        extendVec η (c • (t+(s 1/c) • p)) := by
      ext i
      change (η (s 0)+η (s 1))*η (t i)+η (s 1)*back (m:=2) (extendVec η (Fin.append s h)) (i.natAdd 7)=η (c*(t i+(s 1/c)*p i))
      rw [tail,←map_add,←map_mul,←map_mul,←map_add]
      apply congrArg η
      change c*t i+s 1*p i=c*(t i+(s 1/c)*p i)
      field_simp [show c≠0 from den]
    change (_∈O ∧ _∈O ∧ _∈O) ↔ _
    rw [head,head]
    rw [plus,centre]
    change (geomGrid O t ∧ geomGrid O (t+p) ∧ geomGrid O (c • (t+(s 1/c) • p))) ↔ _
    rw [grid,grid,grid,M.smul _ den]
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
    tauto
  rw [polynomialTwists_trace _ rfl]
  unfold phaseSum
  apply Finset.sum_congr rfl
  intro x _
  rw [Set.mem_ofPred_eq,domain]
  have out : (fun i ↦ eval (Fin.append (Fin.append s h) x) ((physicalTwists F O).outputs i))=x := by
    ext i;simp [physicalTwists,xVar,-Fin.natAdd_eq_addNat]
  simp only [Set.mem_ofPred_eq]
  rw [out]
  change (if _ then ψ (eval _ (physicalPhase F)+_) else 0)=_
  rw [physicalPhase_eval]

end DimensionGrowth.MovingRadical
