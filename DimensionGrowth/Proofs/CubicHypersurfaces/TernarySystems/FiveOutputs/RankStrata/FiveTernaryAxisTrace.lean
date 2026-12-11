/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryAxisFibre
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareCentreTrace
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareCentreTrace
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryProportionalSums
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitAxisSums

/-! The actual masked double-endpoint trace on an axial shift of the
square-centre model. Only the two normalized twist frequencies D and B
can both vanish at a contribution larger than order q^{3/2}. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

def squareAxisCoefficients (U : Vec k 3) (a μ κ : k) (c : Vec k 5) (l : Vec k 3) : Vec k 4 :=
  ![dot l U-μ*κ*(U 2)^3,-a*l 2-μ*dot c (ternarySquareCentreMap U),
    -μ*a*(squareCentreMixedCoefficient c U+3*κ*(U 2)*a),-μ*κ*a^3]

def squareAxisPhase (D B C E s t : k) : k := D*s+B*t+C*t*(1-t)/s+E*t*(1-t)*(1-2*t)/s^2

private theorem axisPhase_value (U : Vec k 3) (a μ κ s t : k) (c : Vec k 5) (l : Vec k 3) (ns : s≠0) :
    let x := squareAxisPoint U a s t
    let b := -μ*(1-t)/s^2
    let r := -μ*t/s^2
    let A := squareAxisCoefficients U a μ κ c l
    b*(κ*(x 2)^3)+r*(κ*((x+squareAxis a) 2)^3)+r*dot c (ternarySquareCentreMap (x+squareAxis a))+dot l x=
      squareAxisPhase (A 0) (A 1) (A 2) (A 3) s t := by
  simp [squareAxisPhase,squareAxisCoefficients,squareCentreMixedCoefficient,squareAxis,squareAxisPoint,
    dot,ternarySquareCentreMap,Fin.sum_univ_succ]
  field_simp
  ring

/-- This identity uses the rational scalar parameters, so the domain is
the same for every nontrivial additive character. -/
theorem fiveTernary_axis_trace [Fintype k] (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5)
    (defined : ∀ i,M.outputs i=geometric (H.outputs i)) (model : ∀ x,H.mapValue x=ternarySquareCentreMap x)
    (κ : k) (res : ∀ x,eval x H.residual=κ*(x 2)^3) (U : Vec k 3) (unit : U 0=1 ∨ U 1=1)
    (a μ : k) (nm : μ≠0) (c : Vec k 5) (l : Vec k 3) (ψ : AddChar k ℂ) :
    let A := squareAxisCoefficients U a μ κ c l
    twoEndpointTrace H M ψ (Fin.append (squareAxis a) (μ • ternarySquareCentreMap U)) (Fin.append c l)=
      ∑ s : k,∑ t : k,if squareAxisOpen s t then ψ (squareAxisPhase (A 0) (A 1) (A 2) (A 3) s t) else 0 := by
  intro A
  let p := squareAxis a
  let v := μ • ternarySquareCentreMap U
  let g (z : Vec k (3+2)) := let x : Vec k 3 := front z
    back z 0*eval x H.residual+back z 1*eval (x+p) H.residual+
      dot (Fin.append c l) (Fin.append (back z 1 • H.mapValue (x+p)) x)
  have trace : twoEndpointTrace H M ψ (Fin.append p v) (Fin.append c l)=
      ∑ z : Vec k (3+2),if z∈twoEndpointFiber H p v then ψ (g z) else 0 := by
    unfold twoEndpointTrace phaseSum
    rw [show front (Fin.append p v)=p from funext (Fin.append_left p v),
      show back (Fin.append p v)=v from funext (Fin.append_right p v)]
    simp only [Set.mem_ofPred_eq,rational_twoEndpointFiber H M defined]
    rfl
  rw [trace,fiveTernary_axis_reindex H model U unit a μ nm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  split_ifs with op
  · apply congrArg ψ
    let x := squareAxisPoint U a s t
    let r := -μ*t/s^2
    let b := -μ*(1-t)/s^2
    have pair (u : Vec k 5) : dot (Fin.append c l) (Fin.append u x)=dot c u+dot l x := by
      rw [dot,Fin.sum_univ_add (a:=5) (b:=3)]
      simp [dot,-Fin.natAdd_eq_addNat]
    have val : g (squareAxisLift U a μ s t)= b*(κ*(x 2)^3)+r*(κ*((x+p) 2)^3)+r*dot c (ternarySquareCentreMap (x+p))+dot l x := by
      change g (Fin.append x ![b,r])=_
      simp only [g,show front (Fin.append x ![b,r])=x from funext (Fin.append_left x ![b,r]),
        show back (Fin.append x ![b,r])=![b,r] from funext (Fin.append_right x ![b,r]),Matrix.cons_val_zero,
        Matrix.cons_val_one,Matrix.cons_val_fin_one,res,model,pair]
      rw [show dot c (r • ternarySquareCentreMap (x+p))=r*dot c _ from dotProduct_smul ..]
      ring
    exact val.trans (axisPhase_value U a μ κ s t c l op.1)
  · rfl

private theorem axisCubicSum [Fintype k] [NeZero (2:k)] (ψ : AddChar k ℂ) (nt : ψ≠1) (p3 : ringChar k≠3)
    (D B C E : k) (ne : E≠0) :
    ‖∑ s : k,∑ t : k,if squareAxisOpen s t then ψ (squareAxisPhase D B C E s t) else 0‖≤
      residueSize k*(2+2*Real.sqrt (residueSize k)) := by
  have each (s : k) : ‖∑ t : k,if squareAxisOpen s t then ψ (squareAxisPhase D B C E s t) else 0‖≤2+2*Real.sqrt (residueSize k) := by
    by_cases ns : s=0
    · simp [ns,squareAxisOpen];positivity
    let f := squareAxisPhase D B C E s
    have miss := maskedCharacterDifference ψ (squareAxisOpen s) f {0,1} (fun t h ↦ ⟨ns,by simpa using h⟩)
    have cap : ({0,1}:Finset k).card≤2 := Finset.card_le_two
    have form (t : k) : f t=cubicValue (2*E/s^2) (-C/s-3*E/s^2) (B+C/s+E/s^2) (D*s) t := by
      dsimp [f,squareAxisPhase,cubicValue];ring
    have complete := cubicCharacterSum_bound ψ nt p3 (2*E/s^2) (-C/s-3*E/s^2) (B+C/s+E/s^2) (D*s)
      (div_ne_zero (mul_ne_zero (NeZero.ne _) ne) (pow_ne_zero 2 ns))
    have bound : ‖∑ t : k,ψ (f t)‖≤2*Real.sqrt (residueSize k) := by simpa only [form,cubicCharacterSum] using complete
    have tri := norm_add_le ((∑ t : k,if squareAxisOpen s t then ψ (f t) else 0)-∑ t : k,ψ (f t)) (∑ t : k,ψ (f t))
    rw [sub_add_cancel] at tri
    exact tri.trans (add_le_add (miss.trans (Nat.cast_le.mpr cap)) bound)
  exact (norm_sum_le ..).trans ((Finset.sum_le_sum fun s _ ↦ each s).trans_eq (by simp [residueSize,mul_add]))

private theorem axisQuadraticSum [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1) (D B C : k) (active : D≠0 ∨ B≠0 ∨ C≠0) :
    ‖∑ s : k,∑ t : k,if squareAxisOpen s t then ψ (squareAxisPhase D B C 0 s t) else 0‖≤7*residueSize k := by
  let Y : Vec k 2 := ![1,0]
  have nz : Y≠0 := fun h ↦ one_ne_zero (congrFun h 0)
  have op (s t : k) : segreSplitAxisOpen Y 0 s t ↔ squareAxisOpen s t := by
    simp [segreSplitAxisOpen,squareAxisOpen,nz,sub_eq_zero,smul_eq_zero]
    exact fun _ nt no ↦ ⟨nt,fun h ↦ no h.symm⟩
  have eq (s t : k) : segreSplitAxisPhase D B C s t=squareAxisPhase D B C 0 s t := by
    dsimp [segreSplitAxisPhase,squareAxisPhase];ring
  simpa only [op,eq] using segreSplitAxis_quadraticSum ψ nt Y 0 nz D B C active

/-- Uniform estimates on every axial trace. When the cubic term disappears,
the change t=su saves a whole factor q as soon as one coefficient remains. -/
theorem fiveTernary_axis_traceBounds [Fintype k] [NeZero (2:k)] (p3 : ringChar k≠3)
    (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5) (defined : ∀ i,M.outputs i=geometric (H.outputs i))
    (model : ∀ x,H.mapValue x=ternarySquareCentreMap x) (κ : k) (res : ∀ x,eval x H.residual=κ*(x 2)^3)
    (U : Vec k 3) (unit : U 0=1 ∨ U 1=1) (a μ : k) (nm : μ≠0) (c : Vec k 5) (l : Vec k 3) (ψ : AddChar k ℂ) (nt : ψ≠1) :
    let A := squareAxisCoefficients U a μ κ c l
    let V := twoEndpointTrace H M ψ (Fin.append (squareAxis a) (μ • ternarySquareCentreMap U)) (Fin.append c l)
    let q := residueSize k
    ‖V‖≤q^2 ∧ (A 3≠0 → ‖V‖≤q*(2+2*Real.sqrt q)) ∧
      (A 3=0 → (A 0≠0 ∨ A 1≠0 ∨ A 2≠0) → ‖V‖≤7*q) := by
  intro A V q
  have tr := fiveTernary_axis_trace H M defined model κ res U unit a μ nm c l ψ
  change V=_ at tr
  rw [tr]
  refine ⟨?_,axisCubicSum ψ nt p3 (A 0) (A 1) (A 2) (A 3),?_⟩
  · let f (s t : k) := if squareAxisOpen s t then ψ (squareAxisPhase (A 0) (A 1) (A 2) (A 3) s t) else 0
    have one (s t : k) : ‖f s t‖≤1 := by dsimp only [f];split_ifs <;> simp [AddChar.norm_apply]
    have line (s : k) : ‖∑ t : k,f s t‖≤q := (norm_sum_le ..).trans
      ((Finset.sum_le_sum fun t _ ↦ one s t).trans_eq (by simp [q,residueSize]))
    exact (norm_sum_le ..).trans ((Finset.sum_le_sum fun s _ ↦ line s).trans_eq (by simp [q,residueSize,pow_two]))
  · intro vanish active
    change ‖∑ s : k,∑ t : k,if squareAxisOpen s t then ψ (squareAxisPhase (A 0) (A 1) (A 2) (A 3) s t) else 0‖≤_
    rw [vanish]
    exact axisQuadraticSum ψ nt _ _ _ active

/-- An axial output that does not have a rational normalized presentation
has zero trace, even if the geometric fibre over the closure is nonempty. -/
theorem fiveTernary_axis_trace_or_output [Fintype k] (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5)
    (defined : ∀ i,M.outputs i=geometric (H.outputs i)) (model : ∀ x,H.mapValue x=ternarySquareCentreMap x)
    (a : k) (v : Vec k 5) (w : Vec k 8) (ψ : AddChar k ℂ) :
    twoEndpointTrace H M ψ (Fin.append (squareAxis a) v) w=0 ∨
      ∃ (U : Vec k 3) (μ : k), (U 0=1 ∨ U 1=1) ∧ μ≠0 ∧ v=μ • ternarySquareCentreMap U := by
  by_cases non : (twoEndpointFiber H (squareAxis a) v).Nonempty
  · exact Or.inr (fiveTernary_axis_output H model a v non)
  left
  unfold twoEndpointTrace phaseSum
  rw [show front (Fin.append (squareAxis a) v)=squareAxis a from funext (Fin.append_left (squareAxis a) v),
    show back (Fin.append (squareAxis a) v)=v from funext (Fin.append_right (squareAxis a) v)]
  simp only [Set.mem_ofPred_eq,rational_twoEndpointFiber H M defined]
  simp [Set.not_nonempty_iff_eq_empty.mp non]

/-- The vanishing output has no point in the masked fibre, including at
zero displacement along the axis. -/
theorem fiveTernary_axis_zeroTrace [Fintype k] (H : NormalForms k 3 5) (M : NormalForms (Alg k) 3 5)
    (defined : ∀ i,M.outputs i=geometric (H.outputs i)) (model : ∀ x,H.mapValue x=ternarySquareCentreMap x)
    (a : k) (w : Vec k 8) (ψ : AddChar k ℂ) : twoEndpointTrace H M ψ (Fin.append (squareAxis a) 0) w=0 := by
  rcases fiveTernary_axis_trace_or_output H M defined model a 0 w ψ with zero|⟨U,μ,unit,nm,eq⟩
  · exact zero
  exfalso
  apply nm
  rcases unit with pivot|pivot
  · simpa [ternarySquareCentreMap,pivot] using (congrFun eq 0).symm
  · simpa [ternarySquareCentreMap,pivot] using (congrFun eq 2).symm

end DimensionGrowth
