/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalMask
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilFrequencyCoordinates
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Intersecting the exceptional physical frequencies with a nonzero
displacement quadric adds their codimensions on each fixed scalar slice. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.QuadricRadicalCut
open MaskedRay Pencil
variable {K : Type} [Field K] [IsAlgClosed K]

def shiftFibre (P : Poly K 10) (E : Set (Vec K (12+10))) (z : Vec K (10+10)) : Set (Vec K 2) :=
  {a | eval (front z) P=0 ∧ a∈physicalScalarFibre E z}

theorem shiftFibre_support (b : ℕ) : ∃ B,∀ (K : Type) [Field K] [IsAlgClosed K]
    (P : Poly K 10),P.totalDegree≤2 → P≠0 → ∀ (E : Set (Vec K (12+10))),complexity E b →
    (∀ u,codimAtLeast {w | Fin.append u w∈E} 4) →
    complexity (joint (shiftFibre P E)) B ∧ ∀ a,codimAtLeast {z | a∈shiftFibre P E z} 5 := by
  let c := (22+13)
  let e := 22+b
  refine ⟨c+e+c*e,?_⟩
  intro K _ _ P dp nz E cx fibres
  let Z := {h : Vec K 10 | eval h P=0}
  let U : Chart K 10 := ⟨[P],[]⟩
  have cZ : complexity Z 13 := by
    have eq : U.carrier=Z := by ext h;simp [U,Z,Chart.carrier]
    rw [←eq]
    exact Chart.complexity_carrier (b:=2) (by simp [U,Chart.bounded,dp])
  let f := LinearMap.funLeft K K (fun i : Fin 10 ↦ (i.castAdd 10).castAdd 2)
  let g := LinearMap.funLeft K K (fun i : Fin 10 ↦ i.castAdd 10)
  let regroup := assocBlocks (K:=K) 2 10 10
  have read (a : Vec K 2) (z : Vec K (10+10)) :
      regroup (Fin.append a z)=Fin.append (Fin.append a (front z)) (back z) := by
    change Fin.append (Fin.append (front (Fin.append a z)) (front (back (m:=2) (Fin.append a z)))) (back (back (m:=2) (Fin.append a z)))=_
    rw [show front (n:=20) (Fin.append a z)=a from funext (Fin.append_left a z),show back (m:=2) (Fin.append a z)=z from funext (Fin.append_right a z)]
  obtain ⟨ce,_⟩ := physicalScalarFibre_support (by decide : 4≤10) E cx fibres
  constructor
  · have eq : joint (shiftFibre P E)=(f ⁻¹' Z) ∩ joint (physicalScalarFibre E) := by ext z;rfl
    exact eq ▸ (complexity_linearPullback f cZ).inter ce
  intro a
  let Y := {z : Vec K (10+10) | regroup (Fin.append a z)∈E}
  let W := (g ⁻¹' Z) ∩ Y
  have cy : complexity Y (22+b) := (complexity_linearPullback regroup cx).fibre a
  have cw := (complexity_linearPullback g cZ).inter cy
  have eq : {z | a∈shiftFibre P E z}=W := by ext z;change _ ↔ _ ∧ regroup (Fin.append a z)∈E;rw [read];rfl
  refine Or.inr ⟨by decide,?_⟩
  rw [eq]
  have dim := incidence_dimension_over_head (m:=10) (n:=10) (a:=9) (d:=6) W cw Z
    (hypersurface_dimAtMost (d:=9) nz) (fun _ hz ↦ hz.1) (fun h ↦ by
      rcases fibres (Fin.append a h) with empty | ⟨_,cap⟩
      · apply dimAtMost_subset _ (Or.inl empty)
        intro w hit
        have mem := hit.2
        change regroup (Fin.append a (Fin.append h w))∈E at mem
        change Fin.append (Fin.append a h) w∈E
        simpa only [read,left_append,right_append] using mem
      · apply dimAtMost_subset _ (dimAtMost_of_affineDim_le _ cap)
        intro w hit
        have mem := hit.2
        change regroup (Fin.append a (Fin.append h w))∈E at mem
        change Fin.append (Fin.append a h) w∈E
        simpa only [read,left_append,right_append] using mem)
  exact affineDim_le_of_dimAtMost dim

end DimensionGrowth.QuadricRadicalCut
