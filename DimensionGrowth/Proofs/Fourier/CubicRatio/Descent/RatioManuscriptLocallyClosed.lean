/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioLocallyClosedChartLocus
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.BinaryRatioPullback
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! Locally closed scheme loci for the binary cubic pullback in the count with a plane in the base
and the determinant-open scalar pencil in the six-variable regular-pencil count. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
namespace DimensionGrowth.RatioLeray
open EndpointOrthogonality Deligne CurveMarkedIdeal CubicRatio
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {n : ℕ}
local notation "Ω" => Alg k
local notation "A" n:arg => Spec (.of (Poly (Alg k) n))

private def equationChart (D : Poly Ω n) (ps : List (Poly Ω n)) : Set (A n) :=
  (PrimeSpectrum.basicOpen D).1 ∩ PrimeSpectrum.zeroLocus {f | f ∈ ps}

private theorem equationChart_lc (D : Poly Ω n) (ps : List (Poly Ω n)) : IsLocallyClosed (equationChart D ps) :=
  (PrimeSpectrum.basicOpen D).isOpen.isLocallyClosed.inter (PrimeSpectrum.isClosed_zeroLocus _).isLocallyClosed

private theorem equationChart_cut (D : Poly Ω n) (ps : List (Poly Ω n)) (S : Set (Vec Ω n))
    (pts : ∀ x, x ∈ S ↔ eval x D ≠ 0 ∧ ∀ f ∈ ps, eval x f = 0) (d : ℕ) :
    canonicalSupportCut Ω S d = schemeSupportCut (equationChart D ps) d := by
  have cons : IsConstructible (equationChart D ps) :=
    ((TopologicalSpace.NoetherianSpace.isCompact _).isConstructible (PrimeSpectrum.basicOpen D).isOpen).inter
      (((TopologicalSpace.NoetherianSpace.isCompact _).isConstructible (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl).of_compl)
  apply canonicalSupportCut_eq_scheme _ _ cons
  intro x
  exact (pts x).symm

/-- The original binary signed graph and the graph used by the false-chart
ratio call have locally closed prime loci for their complete canonical cuts. -/
theorem binary_manuscriptLoci (P : Poly k 2) (U : k) (w : Vec Ω 3) :
    ∃ V W : Set (A 5), IsLocallyClosed V ∧ IsLocallyClosed W ∧
      ∀ d, canonicalSupportCut Ω (graphSource P U w) d = schemeSupportCut V d ∧
        canonicalSupportCut Ω (pullSource P U w) d = schemeSupportCut W d := by
  let V := equationChart (binaryDen 2) (originalEquations P U w)
  let W := equationChart (binaryDen 3) (pullEquations P U w)
  exact ⟨V,W,equationChart_lc _ _,equationChart_lc _ _,fun d ↦
    ⟨equationChart_cut _ _ _ (originalMask P U w) d,equationChart_cut _ _ _ (pullMask P U w) d⟩⟩

/-- On the prescribed open, the original phase graph has equation `D z = N`, with `deg D ≤ 6` and
`deg N ≤ 9`. -/
theorem determinantPencil_originalGraph (P : Pencil Ω 6) (ν : Vec Ω 6) (l : Vec Ω 2) :
    let D := (pencilPolynomial P).det
    let N := pencilNumerator P ν l
    D.totalDegree ≤ 6 ∧ N.totalDegree ≤ 9 ∧ ∀ x ∈ (determinantPencilFibre P ν l).domain 0, ∀ z,
      z = (determinantPencilFibre P ν l).value 0 x ↔ eval x D*z = eval x N := by
  obtain ⟨hD,_,hN,pts⟩ := Pencil.graphDegrees Ω P ν l
  exact ⟨hD,hN,pts⟩

/-- Both ratio charts for the actual determinant-open dilation carry the
locally closed selector at every depth, including the étale double cover. -/
theorem determinantPencil_ratioLocus (P : Pencil Ω 6) (ν : Vec Ω 6) (l : Vec Ω 2) (U κ : Ω) (nz : U ≠ 0) (cover : Bool) :
    let F := dilation (determinantPencilFibre P ν l)
    ∃ W : Set (A 4), IsLocallyClosed W ∧
      ∀ d, canonicalSupportCut Ω ((ratioPullback F U κ cover).domain 0) d = schemeSupportCut W d := by
  let V : (A 2).Opens := PrimeSpectrum.basicOpen (pencilPolynomial P).det
  let F := dilation (determinantPencilFibre P ν l)
  have pts (u : Ω) (_ : u ≠ 0) (x : Vec Ω 2) : parameterPoint (aeval x) ∈ (V : Set (A 2)) ↔ x ∈ F.domain ![u] := Iff.rfl
  exact ⟨fixedLocusRatioChart V U cover,fixedLocusRatioChart_locallyClosed (K := Ω) (n := 2) V V.isOpen.isLocallyClosed U cover,
    fixedLocusRatioChart_originalCut V F pts U κ nz cover V.isOpen.isLocallyClosed⟩

end DimensionGrowth.RatioLeray
