/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLineTopDimension
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreSplitRow

/-! Explicit frequency and displacement tests on the base field, and
their inclusion in the corresponding geometric incidence on the same
original coordinates. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {N : ℕ}

def quadricZeroLineTopTwists (F : Poly k (N+3)) (g : Vec k 2) (h w : Vec k (N+3)) (u : k) : Prop :=
  dot w (quadricZeroLineDirection N g)+u*eval h (quadricZeroLineMixedPolynomial F (quadricZeroLineDirection N g))=0 ∧
    dot w h+2*u*eval h F=0

def quadricZeroLineZeroOutput (M : Mat k N) (B : Fin N → Poly k 3) (h w : Vec k (N+3)) (u : k) : Prop :=
  front (m:=N) w+u • quadricZeroCentreShift M B (front h) (back h)=0

theorem quadricZeroLine_top_conditions (F : Poly k (N+3)) (M : Mat k N) (B : Fin N → Poly k 3)
    (g : Vec k 2) (h w : Vec k (N+3)) (u : k)
    (compat : quadricZeroLineZeroOutput M B h w u) (top : quadricZeroLineTopTwists F g h w u) :
    let A := quadricZeroLineMixedPolynomial F (quadricZeroLineDirection N g)
    let T := ((fun i ↦ eval h (quadricZeroCentreShiftPolynomials M B i)),eval h A,2*eval h F)
    quadricZeroLineFrequency g h w=(-u) • T := by
  intro A T
  have ev (i : Fin N) : eval h (quadricZeroCentreShiftPolynomials M B i)=
      quadricZeroCentreShift M B (front h) (back h) i := by
    have e := quadricZeroCentre_shiftPolynomials_eval M B (front h) (back h) i
    rwa [show Fin.append (front (m:=N) h) (back (m:=N) h)=h from Fin.append_castAdd_natAdd] at e
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
  · have eq : (front (m:=N) w) i+u*quadricZeroCentreShift M B (front h) (back h) i=0 := congrFun compat i
    change (front (m:=N) w) i=(-u)*eval h (quadricZeroCentreShiftPolynomials M B i)
    rw [ev,neg_mul]; exact add_eq_zero_iff_eq_neg.mp eq
  · change dot w (quadricZeroLineDirection N g)=(-u)*eval h A
    rw [neg_mul]; exact add_eq_zero_iff_eq_neg.mp top.1
  · change dot w h=(-u)*(2*eval h F)
    linear_combination top.2

private theorem zeroLine_extend_dot {n : ℕ} (a b : Vec k n) :
    dot (extendVec (algebraMap k (Alg k)) a) (extendVec (algebraMap k (Alg k)) b)=(algebraMap k (Alg k)) (dot a b) := by
  simp [dot,extendVec,map_sum,map_mul]

private theorem zeroLine_extend_direction (g : Vec k 2) :
    quadricZeroLineDirection N (extendVec (algebraMap k (Alg k)) g)=
      extendVec (algebraMap k (Alg k)) (quadricZeroLineDirection N g) := by
  funext i
  cases i using Fin.addCases with
  | left j => simp [quadricZeroLineDirection,extendVec,-Fin.natAdd_eq_addNat]
  | right j =>
    cases j using Fin.cases <;> simp [quadricZeroLineDirection,extendVec,flagTailLift,-Fin.natAdd_eq_addNat]

theorem quadricZeroLine_topSet_grid (S : Set (Vec (Alg k) (N+3))) (g : Vec k 2)
    (D : Fin N → Poly k (N+3)) (A B : Poly k (N+3)) (x : Vec k ((N+3)+(N+3))) (u : k) :
    let h : Vec k (N+3) := front x
    let w : Vec k (N+3) := back x
    geomGrid S h → (back (m:=N) h) 0 ≠ 0 →
      quadricZeroLineFrequency g h w=u • ((fun i ↦ eval h (D i)),eval h A,eval h B) →
      geomGrid (quadricZeroLineTopSet S (extendVec (algebraMap k (Alg k)) g)
        (fun i ↦ geometric (D i)) (geometric A) (geometric B)) x := by
  intro h w sh hp eq
  let ι := algebraMap k (Alg k)
  let h' := extendVec ι h
  let w' := extendVec ι w
  have ev (P : Poly k (N+3)) : eval h' (geometric P)=ι (eval h P) :=
    (eval_map ..).trans (eval₂_comp ι h P).symm
  refine ⟨sh,show ι ((back (m:=N) h) 0) ≠ 0 from (map_ne_zero ι).mpr hp,ι u,?_⟩
  change quadricZeroLineFrequency (extendVec ι g) h' w'=ι u • ((fun i ↦ eval h' (geometric (D i))),eval h' (geometric A),eval h' (geometric B))
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
  · change ι ((front (m:=N) w) i)=ι u*eval h' (geometric (D i))
    rw [ev,←map_mul]; exact congrArg ι (congrFun (congrArg Prod.fst eq) i)
  · change dot w' (quadricZeroLineDirection N (extendVec ι g))=ι u*eval h' (geometric A)
    rw [zeroLine_extend_direction,zeroLine_extend_dot,ev,←map_mul]
    exact congrArg ι (congrArg (fun t ↦ t.2.1) eq)
  · change dot w' h'=ι u*eval h' (geometric B)
    rw [zeroLine_extend_dot,ev,←map_mul]
    exact congrArg ι (congrArg (fun t ↦ t.2.2) eq)

end DimensionGrowth
