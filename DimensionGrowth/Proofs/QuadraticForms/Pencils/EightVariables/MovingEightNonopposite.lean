/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightCentreBudget
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSingularBudget
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightAdmissibleOpen
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPair

/-! The complete nonopposite Fourier transform in a moving presentation
over the residue field, on both original translated endpoint conditions. -/
public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.MovingEightPair

/-- Present the original masked transform with all eight coordinates retained.
The free directions are summed only after applying the centre identity. -/
private def fullEndpoint {k : Type} [Field k] (F : Poly k 8) (hom : F.IsHomogeneous 3)
    (P : Pencil k 2) (reg : P.regular) (H : Poly k 2) (hH : H.IsHomogeneous 2) (nz : H≠0) :
    Endpoint k 8 0 8 where
  F := F
  openSet := endpointOpen P H
  normalOpen := endpointOpen P H
  frame := {
    toFun := fun x ↦ (0,x)
    invFun := Prod.snd
    left_inv := fun _ ↦ rfl
    right_inv := fun x ↦ Prod.ext (Subsingleton.elim ..) rfl
    map_add' := fun _ _ ↦ Prod.ext (Subsingleton.elim ..) rfl
    map_smul' := fun _ _ ↦ Prod.ext (Subsingleton.elim ..) rfl }
  H := fun i ↦ i.elim0
  quad := fun i ↦ i.elim0
  G := geometric F
  cubic := hom.map _
  open_eq := fun _ ↦ Iff.rfl
  descent := by
    obtain ⟨_,_,_,_,_,_,stable⟩ := endpointOpen_admissible P reg H hH nz
    exact stable
  eqn := fun x ↦ by simp [dot]

/-- All centres together on the eight adapted variables. The uniform
amplitude 88 is 12 for zero and regular centres plus 4 times 19 for rays. -/
theorem nonopposite_fitsFifth : ∃ c, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2),
    F.IsHomogeneous 3 → P.regular → P.minRank 1 → (∀ i, (b i).IsHomogeneous 2) → H.IsHomogeneous 2 → H≠0 →
    (∀ a y,eval (Fin.append a y) F=dot a (output b H y)+remainder P y) →
    (b=0 ∨ ¬∃ v,compatibleBinary b H v) →
    ∀ (ψ : AddChar k ℂ), ψ≠1 → ringChar k≠2 →
      fitsFifth (n:=8) (fun z ↦ scalarPiece ψ F {x | onOpen P H (back (m:=3) x)}
        (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) 88 c := by
  obtain ⟨c,core⟩ := zeroRegular_fitsFifth
  obtain ⟨d,rays⟩ := singular_fitsFifth
  refine ⟨c+d,?_⟩
  intro k _ _ _ _ F P b H hom reg rank hb hH nz model frame ψ nt odd
  let E := fullEndpoint F hom P reg H hH nz
  let e := LinearEquiv.refl k (Vec k 8)
  let G := linearPullback e.toLinearMap F
  have cube : G.IsHomogeneous 3 := homogeneous_linearPullback _ hom
  have form a y : eval (Fin.append a y) G=dot a (output b H y)+remainder P y :=
    (eval_linearPullback ..).trans (model a y)
  have both := fitsFifth_add (by norm_num : (0:ℝ)≤12) (by norm_num : (0:ℝ)≤76)
    (core k G P b H cube hb hH nz form frame ψ nt odd) (rays k G P b H cube reg rank hb hH nz form ψ nt odd)
  have dual (l : Vec k 8) : quotientFourierFrequency e.toLinearMap l=l := by
    apply (dotProductEquiv k (Fin 8)).injective
    exact LinearMap.ext fun x ↦ quotientFourierFrequency_dot e.toLinearMap l x
  have mask : {x | geomGrid E.openSet x}={x | onOpen P H (back (m:=3) x)} :=
    Set.ext (endpointOpen_grid P H)
  have decomposed (h l : Vec k 8) := original_split E hom e P b H hb hH model (endpointOpen_grid P H) ψ nt h l
  have split (z : Vec k (8+8)) := decomposed (front (n:=8) z) (back (m:=8) z)
  simp only [original_pair_scalarPiece,mask,dual] at split
  convert both using 1
  · exact funext split
  · norm_num

/-- The complete two-endpoint table for any rational full-rank quotient,
including the frequency restrictions from every original vertex direction. -/
theorem original_nonopposite_fitsFifth (n : ℕ) : ∃ d, ∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:k)] [NeZero (3:k)] (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2),
    F.IsHomogeneous 3 → P.regular → P.minRank 1 → (∀ i, (b i).IsHomogeneous 2) → H.IsHomogeneous 2 → H≠0 →
    (∀ a y,eval (Fin.append a y) F=dot a (output b H y)+remainder P y) →
    (b=0 ∨ ¬∃ v,compatibleBinary b H v) →
    ∀ (ψ : AddChar k ℂ), ψ≠1 → ringChar k≠2 →
    ∀ (L : Vec k n →ₗ[k] Vec k 8), Function.Surjective L →
      fitsFifth (n:=n) (fun z ↦ scalarPiece ψ (linearPullback L F) {x | onOpen P H (back (m:=3) (L x))}
        (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) 88 d := by
  obtain ⟨c,core⟩ := nonopposite_fitsFifth
  obtain ⟨d,lift⟩ := fitsFifth_scalarPiece_surjectivePullback 8 n c
  refine ⟨d,?_⟩
  intro k _ _ _ _ F P b H hom reg rank hb hH nz form frame ψ nt odd L onto
  let S := {x : Vec k 8 | onOpen P H (back (m:=3) x)}
  let keep := fun (_ _ : Vec k 8) (a r : k) ↦ a*r*(a+r)≠0
  have row := core k F P b H hom reg rank hb hH nz form frame ψ nt odd
  have total := lift k L onto ψ nt F S ∅ keep 88 (by norm_num) (by simpa only [Set.mem_empty_iff_false,ite_false] using row)
  simpa only [Set.mem_empty_iff_false,ite_false,S,keep,Set.preimage_ofPred_eq] using total

end DimensionGrowth.MovingEightPair
