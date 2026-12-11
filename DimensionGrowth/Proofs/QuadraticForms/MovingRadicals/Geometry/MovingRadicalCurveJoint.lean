/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalCurveShifts
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPolynomialImageGrid
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayFrequencyCut
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The free-scalar stratum in the original displacement and frequency
variables, before testing cancellation in the two remaining normal frequencies. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil RegularRadical
variable {k : Type} [Field k] {N e : ℕ}

@[expose] def curveFreeJoint (F : Poly k (N+2)) (V : Submodule k (Vec k N)) :
    Set (Vec k ((N+2)+(N+2))) := {z | front (n:=N+2) z∈curveShifts F V ∧ front (m:=N) (n:=2) (back (m:=N+2) z)∈V}

theorem curveFreeJoint_complexity (N : ℕ) : ∃ b,∀ (k : Type) [Field k] [IsAlgClosed k] (F : Poly k (N+2))
    (V : Submodule k (Vec k N)),F.IsHomogeneous 3 → complexity (curveFreeJoint F V) b := by
  let n := N+2
  let m := n+n
  let v := N+(N+1)+1
  let a := m+v+v*2
  refine ⟨a+a+a*a,?_⟩
  intro k _ _ F V hom
  let H (i : Fin N) := rename (Fin.castAdd n) (pderiv (i.castAdd 2) F)
  let W (i : Fin N) : Poly k m := X ((i.castAdd 2).natAdd n)
  have vh (z) : topTwistChartMap H z=front (m:=N) (n:=2) (gradientAt F (front (n:=n) z)) := by
    funext i;simp [topTwistChartMap,H,eval_rename];rfl
  have vw (z) : topTwistChartMap W z=front (m:=N) (n:=2) (back (m:=n) z) := funext fun i ↦ eval_X _
  have eq : curveFreeJoint F V=(topTwistChartMap H ⁻¹' V)∩(topTwistChartMap W ⁻¹' V) := by
    ext z;change (_∈V ∧ _∈V) ↔ (topTwistChartMap H z∈V ∧ topTwistChartMap W z∈V)
    rw [vh,vw]
  have ch (i) : (H i).totalDegree≤2 := (totalDegree_rename_le ..).trans
    (show (pderiv (i.castAdd 2) F).IsHomogeneous 2 from hom.pderiv).totalDegree_le
  have cw (i) : (W i).totalDegree≤2 := by simp [W]
  rw [eq]
  exact (topTwistChart_preimageComplexity H ch (quadricZeroCentre_linearSpace_complexity V)).inter
    (topTwistChart_preimageComplexity W cw (quadricZeroCentre_linearSpace_complexity V))

/-- The independent costs from the tangent frequency and the shift add in
the original joint space. A further condition on the normal frequencies
can be imposed on this same support. -/
theorem curveFreeJoint_codimension [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    {F : Poly k (N+2)} (hom : F.IsHomogeneous 3) (P : Pencil k N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (active : ∀ a∈P.commonRadical,a≠0 → radicalOutput P a≠0) (keep : Vec k 2 → Prop)
    (p q : Vec k 2) (hp : keep p) (hq : keep q) (apart : p 0*q 1-p 1*q 0≠0)
    (cap : ∀ t,keep t → e+finrank k (rayFrequencySpace P t)≤N)
    (V : Submodule k (Vec k N)) (sub : V≤curveFrequencySpace P keep) :
    codimAtLeast (curveFreeJoint F V) ((N-finrank k V)+min e 2) := by
  let n := N+2
  obtain ⟨b,cx⟩ := curveFreeJoint_complexity N
  let W := freeRayFrequencySpace V p (0:Vec k N) false
  have np : p≠0 := fun z ↦ apart (by simp [z])
  have freq : dimAtMost (W : Set (Vec k (N+2))) (finrank k V+2:ℕ) := by
    simpa only [Bool.false_eq_true,ite_false] using freeRayFrequency_dimension V p np (0:Vec k N) false
  have shift := dimAtMost_subset (S:=curveShifts F V) (T:=curveShifts F (curveFrequencySpace P keep)) (fun _ mem ↦ sub mem)
    (curveShifts_dimension hom P model active keep p q hp hq apart cap)
  have dim := incidence_dimension_over_head (a:=n-min e 2) (d:=finrank k V+2) (curveFreeJoint F V) (cx k F V hom)
    (curveShifts F V) shift (fun _ h ↦ h.1) (fun h ↦ dimAtMost_subset (T:=(W : Set _)) (fun w hw ↦ by
      apply (mem_freeRayFrequencySpace V p 0 false w).mpr
      exact ⟨by simpa only [show back (m:=n) (Fin.append h w)=w from funext (Fin.append_right h w)] using hw.2,by simp⟩) freq)
  have size : finrank k V≤N := by simpa using V.finrank_le
  refine Or.inr ⟨by omega,?_⟩
  rw [show (N+2)+(N+2)-((N-finrank k V)+min e 2)=(n-min e 2)+(finrank k V+2) by dsimp [n];omega]
  exact affineDim_le_of_dimAtMost dim

end DimensionGrowth.MovingRadical
