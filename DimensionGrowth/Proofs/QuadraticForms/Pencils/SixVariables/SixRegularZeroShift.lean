/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilZeroCentreStationary
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularPencilCentre
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightPairCentre
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.TangentCurveSections
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularZeroSupport
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRootLines

/-! The tangential gradient and its unique zero over each regular shift
direction. In the sixteen actual coordinates this graph has dimension four. -/

public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixRegular.ZeroCentre
variable {k : Type} [Field k]

theorem tangentGradient [NeZero (2:k)] [NeZero (3:k)] (P : Pencil k 6) {F : Poly k 8} (hom : F.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (h : Vec k 8) : let d := front (m:=6) (n:=2) h; let p := back (m:=6) (n:=2) h
      front (m:=6) (n:=2) (gradientAt F h)=(2:k) • ((P.matrix p) *ᵥ d)+(fun i ↦ eval p (P.b i)) :=
  Pencil.ZeroCentre.tangentGradient P hom model h

theorem stationarySupport : ∃ B : ℕ, ∀ (k : Type) [Field k] [NeZero (2:k)] (P : Pencil k 6),
    ∃ S : Set (Vec (Alg k) 16),complexity S B ∧ codimAtLeast S 12 ∧
      ∀ (d v : Vec k 6) (p l : Vec k 2),(P.matrix p).det≠0 → v=0 →
        (2:k) • ((P.matrix p) *ᵥ d)+(fun i ↦ eval p (P.b i))=0 →
        geomGrid S (Fin.append (Fin.append d p) (Fin.append v l)) :=
  Pencil.ZeroCentre.stationarySupport 6 (by decide)

end DimensionGrowth.SixRegular.ZeroCentre
