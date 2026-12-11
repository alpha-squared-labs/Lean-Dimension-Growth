/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! Projection over the single binary slope retains codimension four
on every original scalar slice of the physical parameter space. -/
public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineRankThree_conicIncidenceProjection (b : ℕ) :
    ∃ B,∀ (K : Type) [Field K] [IsAlgClosed K] (E : Set (Vec K (2+((9+1)+9)))),complexity E b →
      (∀ (s : Vec K 2) (h : Vec K 9) (a : Vec K 1),dimAtMost {w : Vec K 9 | Fin.append s (Fin.append (Fin.append h a) w)∈E} 4) →
      ∃ S : Vec K (9+9) → Set (Vec K 2),complexity (joint S) B ∧ (∀ s,codimAtLeast {z | s∈S z} 4) ∧
        ∀ (s : Vec K 2) (h w : Vec K 9) (a : Vec K 1),Fin.append s (Fin.append (Fin.append h a) w)∈E → s∈S (Fin.append h w) := by
  let drop : Fin (9+9) → Fin ((9+1)+9) := Fin.append (fun i : Fin 9 ↦ (i.castAdd 1).castAdd 9) (Fin.natAdd 10)
  let order : Fin ((9+9)+2) → Fin (2+((9+1)+9)) := Fin.append (fun i : Fin (9+9) ↦ (drop i).natAdd 2) (Fin.castAdd 19)
  obtain ⟨B,size⟩ := constructibleCoordinateImage_bound 21 20 b order
  refine ⟨B,?_⟩
  intro K _ _ E ce fibres
  let T := (fun x : Vec K (2+((9+1)+9)) ↦ x ∘ order) '' E
  let S (z : Vec K (9+9)) := {s : Vec K 2 | Fin.append z s∈T}
  have jointEq : joint S=T := by
    ext x
    change Fin.append (front (n:=2) x) (back (m:=18) x)∈T ↔ x∈T
    rw [show Fin.append (front (n:=2) x) (back (m:=18) x)=x from Fin.append_castAdd_natAdd]
  have read (s : Vec K 2) (x : Vec K ((9+1)+9)) : (Fin.append s x) ∘ order=Fin.append (x ∘ drop) s := by
    funext i
    cases i using Fin.addCases <;> simp [order,Function.comp_def,-Fin.natAdd_eq_addNat]
  have keep (h : Vec K 9) (a : Vec K 1) (w : Vec K 9) : (Fin.append (Fin.append h a) w) ∘ drop=Fin.append h w := by
    funext i
    cases i using Fin.addCases <;> simp [drop,-Fin.natAdd_eq_addNat]
  refine ⟨S,jointEq ▸ size K E ce,?_,?_⟩
  · intro s
    let Y := {x : Vec K ((9+1)+9) | Fin.append s x∈E}
    have dim := incidence_dimension_over_head (m:=10) (n:=9) (a:=10) (d:=4) Y (ce.fibre s) Set.univ
      (dimAtMost_of_affineDim_le _ (affineDim_univ 10).le) (fun _ _ ↦ Set.mem_univ _) (fun u ↦ by
        have eq : Fin.append (front (m:=9) (n:=1) u) (back (m:=9) (n:=1) u)=u := Fin.append_castAdd_natAdd
        change dimAtMost {w : Vec K 9 | Fin.append s (Fin.append u w)∈E} 4
        simpa only [eq] using fibres s (front (m:=9) (n:=1) u) (back (m:=9) (n:=1) u))
    have sub : {z | s∈S z}⊆(fun x : Vec K ((9+1)+9) ↦ x ∘ drop) '' Y := by
      rintro z ⟨x,hx,eq⟩
      let u := front (n:=19) x
      let y := back (m:=2) (n:=19) x
      have rep : Fin.append u y=x := Fin.append_castAdd_natAdd
      have e : Fin.append (y ∘ drop) u=Fin.append z s := (read u y).symm.trans (rep ▸ eq)
      have one := congrArg (front (n:=2) (m:=18)) e
      have two := congrArg (back (n:=2) (m:=18)) e
      exact ⟨y,by change Fin.append s y∈E;simpa only [show u=s from (funext (Fin.append_right (y ∘ drop) u)).symm.trans (two.trans (funext (Fin.append_right z s)))] using (rep ▸ hx : Fin.append u y∈E),
        (funext (Fin.append_left (y ∘ drop) u)).symm.trans (one.trans (funext (Fin.append_left z s)))⟩
    exact Or.inr ⟨by decide,(affineDim_mono sub).trans (affineDim_le_of_dimAtMost (coordinateImage_dimAtMost dim drop))⟩
  intro s h w a mem
  exact ⟨_,mem,(read s _).trans (congrArg (fun z ↦ Fin.append z s) (keep h a w))⟩

end DimensionGrowth
