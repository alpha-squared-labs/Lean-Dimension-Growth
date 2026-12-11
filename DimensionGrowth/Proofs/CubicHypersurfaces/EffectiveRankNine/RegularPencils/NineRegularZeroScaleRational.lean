/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularZeroScaleIncidence
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreNonzeroRow
import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryOppositeFiniteRows
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryOppositeFiniteRows

/-! The geometric compatible-scale fibre contains the indices of every
nonzero original fixed-scale contribution, with the original ratio mask. -/
public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem fixedScale_vanishes_off {k : Type} [Field k] [Fintype k] [NeZero (2:k)]
    (M : Mat k 6) (sym : M.IsSymm) (B : Fin 6 → Poly k 3) (hb : ∀ i,(B i).IsHomogeneous 2)
    (C : Vec k 3 → k) (d v : Vec k 6) (p l : Vec k 3) (hp : p 0≠0)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (U : k) (keep : k → Vec k 2 → Prop) :
    let η := algebraMap k (Alg k)
    let G := fun i ↦ geometric (B i)
    let D := quadricZeroCentreShiftPolynomials (M.map η) G
    let Q := quadricZeroCentreRestriction G
    (fun _ : Fin 1 ↦ η U)∉outputScales D Q (extendVec η (Fin.append (Fin.append d p) v)) →
      quadricZeroCentreFixedUSum M B C d v p l ψ U keep=0 := by
  classical
  intro η G D Q off
  rw [quadricZeroCentre_fixedU_orthogonality M sym B hb C d v p l ψ nt,mul_eq_zero]
  right
  apply Finset.sum_eq_zero
  intro ρ _
  apply Finset.sum_eq_zero
  intro z hz
  have compat : v+U • quadricZeroCentreShift M B d p+(U/(ρ*(1-ρ))) •
      (fun i ↦ eval z (quadricZeroCentreRestriction B i))=0 := (Finset.mem_filter.mp hz).2.2
  let σ := -(U/(ρ*(1-ρ)))
  have eq : v+U • quadricZeroCentreShift M B d p=σ • (fun i ↦ eval z (quadricZeroCentreRestriction B i)) := by
    dsimp only [σ]
    rw [neg_smul];exact add_eq_zero_iff_eq_neg.mp compat
  let d' := extendVec η d
  let p' := extendVec η p
  let v' := extendVec η v
  let z' := extendVec η z
  have app {a b : ℕ} (x : Vec k a) (y : Vec k b) :
      extendVec η (Fin.append x y)=Fin.append (extendVec η x) (extendVec η y) := by
    funext i;cases i using Fin.addCases <;> simp [extendVec,-Fin.natAdd_eq_addNat]
  have ev (t : Vec k 3) (f : Poly k 3) : eval (extendVec η t) (geometric f)=η (eval t f) :=
    (eval_map ..).trans (eval₂_comp η t f).symm
  have shift (i) : eval (Fin.append d' p') (D i)=η (quadricZeroCentreShift M B d p i) := by
    rw [show eval _ (D i)=_ from quadricZeroCentre_shiftPolynomials_eval (M.map η) G d' p' i]
    change (2*η (p 0))*((M.map η).mulVec d' i)+eval p' (G i)=η (2*p 0*M.mulVec d i+eval p (B i))
    rw [ev,show ((M.map η).mulVec d' i)=_ from (η.map_mulVec M d i).symm,map_add,map_mul,map_mul,map_ofNat]
  have tail := largeTernary_restrict_map η B
  have qo (i) : eval z' (Q i)=η (eval z (quadricZeroCentreRestriction B i)) := by
    change eval z' ((quadricZeroCentreRestriction (fun i ↦ MvPolynomial.map η (B i))) i)=_
    rw [←tail]
    exact (eval_map ..).trans (eval₂_comp η z _).symm
  obtain ⟨r,square⟩ := IsAlgClosed.exists_pow_nat_eq (η σ) (by decide : 0 < 2)
  apply (off _).elim
  rw [app,app]
  change (back (m:=6) (n:=3) (front (n:=6) (Fin.append (Fin.append d' p') v'))) 0≠0 ∧ _
  have first := funext (Fin.append_left (Fin.append d' p') v')
  change (front (Fin.append (Fin.append d' p') v'))=Fin.append d' p' at first
  rw [first,show back (Fin.append d' p')=p' from funext (Fin.append_right d' p')]
  refine ⟨(map_ne_zero η).mpr hp,r • z',funext fun i ↦ ?_⟩
  change Fin.append (Fin.append d' p') v' (i.natAdd 9)+η U*eval (Fin.append d' p') (D i)=eval (r • z') (Q i)
  have quad : (Q i).IsHomogeneous 2 := homogeneous_linearPullback (k:=Alg k) flagTailLift ((hb i).map η)
  rw [Fin.append_right,quad.eval_smul,square,qo,shift]
  have e := congrArg η (congrFun eq i)
  change η (v i+U*quadricZeroCentreShift M B d p i)=η (σ*eval z (quadricZeroCentreRestriction B i)) at e
  simpa only [map_add,map_mul,smul_eq_mul,v',extendVec,Function.comp_apply] using e

end DimensionGrowth.NineRegular
